"""Build and acknowledge a durable request from an accepted, re-linted verdict."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

OID = re.compile(r'[0-9a-f]{40}')
PATH = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args], text=True, timeout=8).rstrip('\n')


def checked_request(work, row_file, pr, head, path, mode, lint_file):
    repo = work / 'base'
    row = row_file.read_text(encoding='utf-8').removesuffix('\n')
    fields = row.split('\t')
    if (len(fields) not in (7, 8) or row_file.name != f'{fields[0]}.{fields[2]}'
            or fields[1] != head or '\n' in row or '\r' in row
            or not re.fullmatch(r'[1-9][0-9]{0,8}', pr) or not OID.fullmatch(head)
            or not PATH.fullmatch(path) or mode not in ('new', 'replace')
            or mode == 'replace' and not path.startswith('proofs/')):
        raise ValueError('original review row does not match the checked submission')
    evidence = json.loads((work / 'artifact/verdict.json').read_text(encoding='utf-8'))
    lint = json.loads(lint_file.read_text(encoding='utf-8'))
    if (evidence.get('verdict') != 'accepted' or lint.get('ok') is not True
            or lint.get('file') != path or int((work / 'artifact/pr.txt').read_text()) != int(pr)):
        raise ValueError('acceptance or trusted lint evidence is missing')
    checked_base = (work / 'writer-lint-base').read_text().strip()
    lint_inputs = ('data', 'statements', 'reductions', 'content/proposals')
    if (not OID.fullmatch(checked_base)
            or git(repo, 'diff', '--cached', '--name-only', checked_base, '--', *lint_inputs)
            or git(repo, 'diff', '--name-only', '--', *lint_inputs, f':(exclude,literal){path}')
            or git(repo, 'ls-files', '--others', '--exclude-standard', '--', *lint_inputs,
                   f':(exclude,literal){path}')):
        raise ValueError('the lint inputs differ from the identified base')
    # The exact content lint read must also be the blob addressed by the reviewed head.
    blob = git(repo, 'rev-parse', '--verify', f'{head}:{path}')
    if (not OID.fullmatch(blob) or git(repo, 'cat-file', '-t', blob) != 'blob'
            or git(repo, 'hash-object', '--no-filters', '--', path) != blob):
        raise ValueError('the linted file differs from the head blob')
    # Lint can run from a warm checkout. Record the tools it actually used.
    tools = git(repo, 'rev-parse', '--verify', 'HEAD:tools')
    if git(repo, 'diff', '--name-only', 'HEAD', '--', 'tools') or not OID.fullmatch(tools):
        raise ValueError('the trusted lint tools changed in the review checkout')
    return dict(pr=int(pr), head=head, checked_base=checked_base, policy_tree=tools,
                blob=blob, path=path, mode=mode, queue_row=row)


def offer(request, limit):
    if not 1 <= limit <= 512:
        raise ValueError('invalid pending limit')
    # Use hex so queue data cannot affect SQL syntax. Keep the URL and row out of
    # command arguments. The default synchronous transaction is required here.
    wire = json.dumps(request, separators=(',', ':')).encode('ascii').hex()
    command = ('SET synchronous_commit = on;\n'
               f"SELECT merger_handoff.offer(convert_from(decode('{wire}', 'hex'), 'UTF8')::jsonb, {limit});\n")
    env = dict(os.environ, PGCONNECT_TIMEOUT='3')
    result = subprocess.run(['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1'],
                            input=command, env=env, capture_output=True, text=True, timeout=8)
    status = result.stdout.strip()
    if result.returncode or status not in ('acknowledged', 'full', 'ordinary'):
        raise RuntimeError('durable acknowledgement could not be confirmed')
    return status


if __name__ == '__main__':
    action, work, original, pr, head, path, mode, lint, *options = sys.argv[1:]
    try:
        request = checked_request(Path(work), Path(original), pr, head, path, mode, Path(lint))
        if action == 'inspect' and not options:
            print(json.dumps(request, separators=(',', ':')))
        elif action == 'offer' and len(options) == 1:
            print(offer(request, int(options[0])))
        else:
            raise ValueError('invalid admission command')
    except (OSError, ValueError, AttributeError, RuntimeError, subprocess.SubprocessError) as error:
        # Database and Git diagnostics can include connection or input details.
        print(f'writer admission deferred ({type(error).__name__})', file=sys.stderr)
        sys.exit(1)
