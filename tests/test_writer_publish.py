"""Exercise the dedicated publisher against a disposable remote."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import writer_publish as writer


class PublisherTest(unittest.TestCase):
    github = 'fixture/repository'

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.repo = self.root / 'base'
        self.remote = self.root / 'remote.git'
        writer.git(self.root, 'init', '-q', '-b', 'main', self.repo)
        writer.git(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        self.git('config', 'user.name', 'Writer test')
        self.git('config', 'user.email', 'writer@example.test')
        self.git('remote', 'add', 'origin', self.remote.as_uri())
        (self.repo / 'tools').mkdir()
        for name in ('lint.py', 'prooflen.py', 'group_commits.py'):
            shutil.copy(TOOLS / name, self.repo / 'tools' / name)
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text(json.dumps({'problems': [
            dict(id=f'known{pr}', kind='known', module='Example', decl='Example.target') for pr in (1, 2, 3)]}))
        self.git('add', '.')
        self.git('commit', '-qm', 'main')
        self.main = self.git('rev-parse', 'HEAD')
        tree = self.git('mktree', data='')
        owner = self.git('commit-tree', tree, '-m', 'owner')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}', f'{owner}:{writer.OWNER}')
        self.tips = writer.remote_tips(self.repo)
        self.rows = []
        for pr in (1, 2, 3):
            self.git('switch', '-q', '--detach', self.main)
            path = f'proofs/known{pr}.lean'
            file = self.repo / path
            file.parent.mkdir(exist_ok=True)
            file.write_text('import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n')
            self.git('add', path)
            self.git('commit', '-qm', f'proof {pr}')
            head = self.git('rev-parse', 'HEAD')
            self.rows.append(dict(id=pr, pr=pr, head=head, path=path, mode='new', checked_base=self.main,
                                  policy_tree=self.git('rev-parse', f'{self.main}:tools'),
                                  blob=self.git('rev-parse', f'{head}:{path}')))
        self.git('switch', '-q', 'main')

    def git(self, *args, **kwargs):
        return writer.git(self.repo, *args, **kwargs)

    def read(self, members, missing=None):
        state = {f'p{member.pr}': dict(number=member.pr, state='OPEN', isDraft=False,
                                      baseRefName='main', headRefOid=member.head) for member in members}
        reply = dict(data=dict(repository=dict(nameWithOwner=self.github,
                         ref=dict(name='main', target=dict(oid=self.main)), **state)))
        if missing is not None and f'p{missing}' in state:
            reply['data']['repository'][f'p{missing}'] = None
            reply['errors'] = [dict(type='NOT_FOUND', path=['repository', f'p{missing}'])]
        return reply

    def prepare(self):
        return writer.prepare(self.repo, self.github, self.tips, self.rows,
                              lambda members: self.read(members, missing=1), lambda row: True, {}, self.root)

    def test_rebuilt_chain_is_verified_then_atomically_published(self):
        plan, rows = self.prepare()
        self.assertEqual([row['pr'] for row in rows], [2, 3])
        self.assertEqual(writer.remote_tips(self.repo), self.tips)
        self.assertFalse((self.repo / 'proofs/known2.lean').exists())
        with patch.object(writer, 'store', return_value='f') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root,
                                            lambda members: self.read(members, missing=2), lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertTrue(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            self.assertEqual(store.call_count, 3)
        remote = writer.remote_tips(self.repo)
        self.assertEqual(remote, {writer.MAIN: plan['main_after'], writer.JOURNAL: plan['journal_after'],
                                  writer.OWNER: plan['owner_after']})
        before = self.main
        for row, member in zip(rows, plan['members'], strict=True):
            self.assertEqual(self.git('show', '-s', '--format=%P', member['merge']), f"{before} {row['head']}")
            self.assertEqual(self.git('diff', '--name-only', before, member['merge']), row['path'])
            self.assertEqual(self.git('rev-parse', f"{member['merge']}:{row['path']}"), row['blob'])
            before = member['merge']

    def test_unknown_older_turn_and_diff_cannot_authorize_a_plan(self):
        self.assertIsNone(writer.prepare(self.repo, self.github, self.tips, self.rows, self.read,
                                         lambda row: False, {}, self.root))
        (self.repo / 'data/catalog.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'clean checkout'):
            self.prepare()


if __name__ == '__main__':
    unittest.main()
