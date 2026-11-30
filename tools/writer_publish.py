"""Prepare and publish checked requests without retaining review checkouts."""
import base64
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import group_receipt
import publication_guard
from writer_admission import OID, PATH, literal, store

MAIN = 'refs/heads/main'
OWNER = 'refs/heads/merger-writer-owner'
JOURNAL = group_receipt.REF
REFS = (MAIN, JOURNAL, OWNER)


@dataclass(frozen=True)
class Revision:
    pr: int
    head: str


def git(repo, *args, data=None, timeout=25):
    return subprocess.check_output(['git', '-C', str(repo), *args], input=data, text=True, timeout=timeout).strip()


def remote_tips(repo):
    tips = dict.fromkeys(REFS)
    for line in git(repo, 'ls-remote', '--refs', 'origin', *REFS).splitlines():
        oid, ref = line.split('\t')
        if ref not in tips or tips[ref] is not None or not OID.fullmatch(oid):
            raise ValueError('invalid remote publication refs')
        tips[ref] = oid
    if not tips[MAIN] or not tips[OWNER]:
        raise ValueError('main or publisher ownership ref is missing')
    return tips


def owner_commit(repo, previous):
    tree = git(repo, 'mktree', data='')
    return git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-p', previous,
               '-m', f'Merger writer {uuid.uuid4()}')


def inputs_match(repo, main, row):
    """Retain the same lint policy and recheck the exact file at current main."""
    if git(repo, 'rev-parse', f'{main}:tools') != row['policy_tree']:
        return False
    if git(repo, 'rev-parse', f"{row['head']}:{row['path']}") != row['blob']:
        return False
    # The worker checkout identified these inputs at checked_base. Catalog or
    # proposal changes require a fresh ordinary review.
    if git(repo, 'diff', '--name-only', row['checked_base'], main, '--', 'data', 'content/proposals'):
        return False
    path = repo / row['path']
    if path.is_symlink() or path.parent.is_symlink():
        return False
    original = path.read_bytes() if path.is_file() else None
    path.parent.mkdir(exist_ok=True)
    try:
        with path.open('wb') as out:
            subprocess.run(['git', '-C', repo, 'cat-file', 'blob', row['blob']], stdout=out, check=True, timeout=8)
        result = subprocess.run([sys.executable, '-I', 'tools/lint.py', row['path'], 'data/catalog.json'], cwd=repo,
                                capture_output=True, text=True, timeout=12)
        lint = json.loads(result.stdout)
        if result.returncode or lint.get('ok') is not True or lint.get('file') != row['path']:
            return False
        prerequisite = lint.get('prerequisite')
        if prerequisite and git(repo, 'diff', '--name-only', row['checked_base'], main, '--',
                                'statements', 'reductions'):
            # A prerequisite and its transitive target can affect the statement
            # the original Lean run checked. Revalidate those through the worker.
            return False
        return True
    finally:
        if original is None:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(original)


def prepare(repo, github_repo, tips, rows, read, turn_clear, titles, scratch):
    """Plan an independently checked chain. Keep excluded rows available."""
    main = tips[MAIN]
    if (not 1 <= len(rows) <= 64 or git(repo, 'rev-parse', 'HEAD') != main
            or git(repo, 'status', '--porcelain', '--', 'tools', 'data', 'content/proposals',
                   'proofs', 'statements', 'reductions')):
        raise ValueError('publisher requires a clean checkout of the proposed main tip')
    held = publication_guard.hold_list(repo, main)
    by_pr = {}
    paths = set()
    for row in rows:
        if (type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or not all(OID.fullmatch(row[key]) for key in ('head', 'checked_base', 'policy_tree', 'blob'))
                or not PATH.fullmatch(row['path']) or row['mode'] not in ('new', 'replace')
                or row['mode'] == 'replace' and not row['path'].startswith('proofs/')):
            raise ValueError('invalid pending review')
        if row['pr'] not in by_pr and row['path'] not in paths and turn_clear(row):
            by_pr[row['pr']] = row
            paths.add(row['path'])
    if not by_pr:
        return None
    members = [Revision(pr, row['head']) for pr, row in by_pr.items()]
    selected = publication_guard.planning_subset(github_repo, main, members, read, held)
    if not selected:
        return None
    spool, results = scratch / 'requests', scratch / 'results'
    spool.mkdir()
    names = {}
    for member in selected:
        row = by_pr[member.pr]
        try:
            if not inputs_match(repo, main, row):
                continue
        except (OSError, ValueError, subprocess.SubprocessError):
            continue
        name = f"1.{member.pr}.1"
        message = f"{titles.get(member.pr) or row['path']} (#{member.pr})".encode()
        (spool / name).write_text(f"{member.pr}\t{member.head}\t{row['path']}\t{row['mode']}\t1\t"
                                  f"{base64.b64encode(message).decode('ascii')}\t-\n")
        names[name] = row
    if not names:
        return None
    with results.open('w') as out:
        built = subprocess.run([sys.executable, '-I', repo / 'tools/group_commits.py', main, spool, *names],
                               cwd=repo.parent, stdout=out, timeout=45)
    if built.returncode:
        return None
    records = [line.split('\t') for line in results.read_text().splitlines()]
    if [record[0] for record in records] != list(names) or any(r[1] not in ('OK', 'RULE') for r in records):
        raise ValueError('incomplete merge chain')
    merged = [(names[name], oid) for name, status, oid in records if status == 'OK']
    if not merged:
        return None
    tip = merged[-1][1]
    receipt = group_receipt.prepare_chain(str(repo), spool, results, main, tip, tips[JOURNAL])
    plan = dict(main_before=main, main_after=tip, journal_before=tips[JOURNAL], journal_after=receipt,
                owner_before=tips[OWNER], owner_after=owner_commit(repo, tips[OWNER]),
                members=[dict(id=row['id'], head=row['head'], merge=oid) for row, oid in merged])
    return plan, [row for row, _ in merged]


def current_plan():
    answer = store('SELECT row_to_json(a) FROM merger_handoff.attempt a;')
    return json.loads(answer) if answer else None


def reconcile(repo, plan, tips):
    """Confirm only an observed receipt and first-parent main chain."""
    main, journal = tips[MAIN], tips[JOURNAL]
    if not journal or journal == plan['journal_before']:
        return False
    for ref, expected, observed in ((MAIN, plan['main_after'], main), (JOURNAL, plan['journal_after'], journal)):
        if observed != expected:
            git(repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', '--depth=512', 'origin', ref)
            chain = git(repo, 'log', '--first-parent', '--max-count=512', '--format=%H', observed)
            if expected not in chain.splitlines():
                return False
    return store(f"SELECT merger_handoff.confirm({literal(plan['main_after'])}, "
                 f"{literal(plan['journal_after'])});") == 't'


def publish(repo, github_repo, plan, rows, root, read, turn_clear):
    """Caller holds the sole writer lock and has quiesced ordinary publishers."""
    before = {MAIN: plan['main_before'], JOURNAL: plan['journal_before'], OWNER: plan['owner_before']}
    after = {MAIN: plan['main_after'], JOURNAL: plan['journal_after'], OWNER: plan['owner_after']}
    if ((root / 'budget_low').exists() or store('SELECT merger_handoff.cooled_down();') != 't'
            or remote_tips(repo) != before or not all(turn_clear(row) for row in rows)):
        return False
    members = [Revision(row['pr'], row['head']) for row in rows]
    held = publication_guard.hold_list(repo, before[MAIN])
    if not publication_guard.eligible_chain(github_repo, before[MAIN], members, read, held):
        return False
    wire = literal(json.dumps(plan, separators=(',', ':')))
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.stage({wire}::jsonb);') != 't':
        return False
    # The staged attempt survives a lost reply. Reconcile it before opening
    # any subsequent transport, including after a runner handover.
    try:
        git(repo, '-c', 'push.negotiate=true', 'push', '--quiet', '--atomic',
            *(f'--force-with-lease={ref}:{before[ref] or ""}' for ref in REFS), 'origin',
            *(f'{after[ref]}:{ref}' for ref in REFS), timeout=35)
    except subprocess.SubprocessError:
        pass
    return reconcile(repo, plan, remote_tips(repo))
