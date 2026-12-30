"""Adversarial controls for the baseline traceability check."""
import unittest

from check_baseline import ROOT, check


class CrosswalkTests(unittest.TestCase):
    def test_corrupt_ledger(self):
        doc = (ROOT / "GAPS.md").read_text(encoding="utf-8")
        row = next(line for line in doc.splitlines() if line.startswith("| AL-GEN-040 |"))
        for bad in ("", row + "\n" + row, row.replace("AL-GEN-040", "AL-GEN-000"),
                    row.replace("AL-11", "AL-99"), row.replace("existing-unverified", "passed"),
                    row.replace("watch", "absent")):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                check(doc.replace(row, bad))
        with self.assertRaisesRegex(ValueError, "invalid reference"):
            check(doc.replace("project/runtime/test_revalidation.py", "missing.py"))
        with self.assertRaisesRegex(ValueError, "different specification"):
            check(doc, b"unrelated source")


if __name__ == "__main__":
    unittest.main()
