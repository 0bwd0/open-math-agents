"""The pure parts of the community attestation fast lane (tools/attest_vote.py): flag file, hashes, commands, tally."""
import hashlib
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import attest_vote as av  # noqa: E402

DATA = b"theorem t : True := trivial\n"
SHA = hashlib.sha256(DATA).hexdigest()


def c(login, body, t, kind="User"):
    return {"user": {"login": login, "type": kind}, "body": body, "created_at": t, "id": int(t[-2:])}


class AttestTest(unittest.TestCase):
    def flag(self, text):
        f = tempfile.NamedTemporaryFile("w", delete=False)
        f.write(text)
        f.close()
        return av.config(f.name)

    def test_flag(self):
        self.assertEqual(self.flag("off\n")[0], "off")
        self.assertEqual(av.config("/nonexistent")[0], "off")
        self.assertEqual(self.flag("# on\n")[0], "off")
        mode, cfg = self.flag("on\n# attesters=9\nattesters=1 min_merged=0 max_per_pass=4\n")
        self.assertEqual(mode, "on")
        self.assertEqual((cfg["attesters"], cfg["min_merged"], cfg["max_per_pass"]), (2, 1, 4))  # clamped
        # the repository default is off
        self.assertEqual(av.config(str(Path(av.ROOT) / ".github" / "community-attest"))[0], "off")

    def test_hashes(self):
        blob = hashlib.sha1(b"blob %d\0" % len(DATA) + DATA).hexdigest()
        self.assertEqual(av.hashes(DATA), {SHA, blob})

    def test_decide(self):
        comments = [
            c("a", f"/verified {SHA}", "2026-01-01T00:00:01"),
            c("b", f"Checked.\n/verified {SHA.upper()}", "2026-01-01T00:00:02"),
            c("author", f"/verified {SHA}", "2026-01-01T00:00:03"),
            c("committer", f"/verified {SHA}", "2026-01-01T00:00:04"),
            c("d", "/verified " + "0" * 64, "2026-01-01T00:00:05"),
            c("e", f"/verified {SHA}", "2026-01-01T00:00:06"),
            c("e", "/withdraw", "2026-01-01T00:00:07"),
            c("bot", f"/verified {SHA}", "2026-01-01T00:00:08", kind="Bot"),
            c("f", f"> /verified {SHA}", "2026-01-01T00:00:09"),
            c("g", f"/verified {SHA}", "2026-01-01T00:00:10"),
            c("newbie", f"/verified {SHA}", "2026-01-01T00:00:11"),
        ]
        trusted = lambda login: (login != "newbie", "too new")
        qualifies = lambda login: (True, "contributor")
        att, obj, ign = av.decide("Author", {"committer"}, DATA, comments, trusted, qualifies, 3)
        self.assertEqual(sorted(att), ["a", "b", "g"])
        self.assertEqual(obj, [])
        self.assertEqual(len(ign), 4)  # author, committer, wrong hash, untrusted
        att, obj, _ = av.decide("Author", set(), DATA, comments + [c("g", "/object wrong theorem", "2026-01-01T00:00:12"),
                                                                   c("h", "/object", "2026-01-01T00:00:13")],
                                trusted, qualifies, 3)
        self.assertEqual(sorted(att), ["a", "b", "committer"])
        self.assertEqual(obj, ["@g", "@h"])

    def test_pending(self):
        data = {"pending": {
            "12": {"date": "2026-01-02", "head": "a" * 40, "path": "proofs/x.lean", "sha256": SHA},
            "11": {"date": "2026-01-01", "head": "b" * 40, "path": "proofs/y.lean", "sha256": SHA},
            "13": {"date": "2026-01-00", "head": "c" * 40, "path": "proofs/../z.lean", "sha256": SHA},
        }}
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            json.dump(data, f)
        out = io.StringIO()
        with redirect_stdout(out):
            av.pending(f.name, 5)
        self.assertEqual([l.split("\t")[0] for l in out.getvalue().splitlines()], ["11", "12"])


if __name__ == "__main__":
    unittest.main()
