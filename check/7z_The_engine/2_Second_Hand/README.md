# Second Hand: receive, test, transmit

**What the engine does here.** It tells a prover whose acts hold from one whose acts do not, and transmits the
trail as a signed receipt. The service that serves the engine says whether a receipt was sealed by that engine and
not altered; a receipt altered by one digit no longer holds.

**Paper.** "The second Hand trusts nothing it receives." "It refuses an altered piece." "The receipt …
passes through a relay and comes out with the same bytes; an altered digit breaks the seal."

**What is done.**
- `decide.py` reads both trails and has the engine transmit the receipt of the honest prover; a run of yours
  writes it to `../out/receipt_transmitted.json`. The receipt of the deposit is
  [`receipts/honest.json`](receipts/honest.json): no run touches it.
- `verify_sdk.py` (step `engine_receipt_sdk`) verifies the receipt online with the Risen Learning SDK: it sends the
  receipt to the door with the gesture Decide (`trail.decide(receipt=…)`). The
  service checks the seal against the engine in service, and answers whether
  it holds, why, and the hundred outcomes it seals. The step requires that the seal holds under the engine of this
  service, that these outcomes are the hundred outcomes read from the public pieces, and that a copy with one
  outcome flipped is refused. It needs the network and a sign-in with Google or Microsoft, as for any data scientist;
  with `check.py --no-sdk`, or with no one at a terminal to sign in, it is not run (neither passed nor failed).
- `verify_outcomes.py` (step `engine_outcomes_offline`) is the reader's own Hand, offline, with Python alone. It
  checks that the outcomes and confidences the receipt seals, one per act (its field `lesson`; the acts themselves
  are not published), are the hundred it reads itself from the public pieces: both pieces of each zero number
  accepted, with the counts 1 and 0 and the bytes their SHA-256 names (outcome 1, 6 controls of 6). It checks the
  receipt of the altered trail taken up again (`receipts/altered_rectified.json`, see the third Hand) the same way. The acceptance itself is recomputed from
  the primes by the step `hundred_receipts` (at every level).

**Result.**

| Check | Result |
|---|---|
| altered prover, reading of the results | "Maybe, if…" (if: refused) |
| seal, under the engine of this service (online, SDK) | holds |
| the 100 sealed outcomes and confidences = the 100 recomputed outcomes and confidences | holds |
| forged copy | refused: "the seal does not hold: this receipt was altered" |
| copy under another signer | not accepted: "this receipt was not sealed by the engine in service (another signer)" |
| the receipt of the altered trail taken up again: seal, 10 refused + 10 rectified outcomes | holds |

A receipt proves who sealed and what was sealed; that the outcomes are right is proved by the public arithmetic
and the Lean readers, which `verify_outcomes.py` re-reads.
