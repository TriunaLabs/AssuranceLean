# Portable refund receipts

One DSSE envelope records one completed request against a synthetic SQLite capture. The verifier authenticates its canonical JSON under a separately supplied Ed25519 root, hashes the input, runs the supplied Lean gate, and compares the writer totals and exact expected row sequence with the post-commit observation. `--proofs` also checks the compiled refund module with `leanchecker` and compares the requirement, theorem types and transitive axiom lists.

From `project/`, with Git, Python 3.11+ and the toolchain in `lean-toolchain` on PATH, run the following. Choose a fresh output directory. On Windows append `.exe` to the gate filename.

```sh
python -m pip install -r runtime/requirements.txt
python -B ../examples/partial-refunds/validate.py --receipts ../validation/my-refunds
python -B runtime/test_refund_receipt.py
python -B runtime/verify_receipt.py ../evidence/refund-receipt.json --roots ../evidence/refund-receipt-roots.json --gate .lake/build/bin/refund_gate --proofs
```

For a fresh clone, run `lake build refund_gate` first, or supply a copy of the recorded binary. Check 3 requires the exact binary hash. Even another build of the same source may differ. Use a fresh receipt from the local replay to verify a different binary. The recorded example includes the signed envelope under `receipt`; the CLI recomputes its verdict. The published root identifies the synthetic sample signer. A reviewer relying on a real signer would obtain the public root independently. Exit codes are 0 for verified, 1 for contradicted and 2 for indeterminate. A missing gate or unavailable toolchain leaves its check indeterminate.

* **Statements.** The inspector takes UTF-8 `reprStr info.type` from Lean's elaborated theorem declaration under the pinned version, then uses Python's standard SHA-256. This includes implicit arguments and constants. The proof body is excluded. Lean's `collectAxioms` independently follows the proof dependencies. The requirement metadata comes from the same declaration as the walkthrough.
* **Premises.** Serialization, exclusive mediation and an immutable captured amount remain assumed. One synthetic schedule observed `SQLITE_BUSY`. That observation covers the two participating connections only. The observer uses a separate read-only connection after commit. Its signed report can expose an intervening writer; its accuracy still depends on the observer and signer. In the controlled race the retry waits for that read.
* **Input and history.** The receipt embeds the full newest-first ledger so an independent process can replay the gate. The observer records rows in insertion order. A transactional sequence counts completed requests per capture, including refusals and replays. A single receipt cannot establish completeness of an entire history.
