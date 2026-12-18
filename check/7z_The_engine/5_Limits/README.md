# Limits

**What the engine does here.** It seals the receipts. The service that serves it says, online, whether a receipt
was sealed by that engine and not altered; the caller gives nothing but the receipt (signed in with Google or
Microsoft to reach the service): a receipt proves which sequence of outcomes the engine of this service sealed.

**Paper.** "The authentication of the issuer of an act remains to be established." "The SDK (dieidos/Risen-Learning) serves the level of the
practice; it does not verify the zero counts."

- The seal of the receipt is verified online, through the Risen Learning SDK, against
  the engine in service: this verification relies on that service, and cannot be made without it
  (step `engine_receipt_sdk`, [`../2_Second_Hand/`](../2_Second_Hand/README.md)). Without the SDK
  (`check.py --no-sdk`), that step is not run; the outcomes and confidences the receipts seal are still compared
  offline with those read from the public pieces (step `engine_outcomes_offline`).
- The step `engine_receipt_sdk` can answer "not run", and says so: run `python ../redemonstrate.py` once, then the check again.
- 8 trails written at once: 88 calls out of 88 answered (median 1.23 s, longest 1.73 s).
- With no call for 310 s, the run resumes: the trail is read again (0.85 s).
- 274 calls in 120 s: none refused, no `429`.
- The door serves the sealed acts, "what if", the comparison of fingerprints and the signed receipt. It does
  not serve the measurements of the engine's organs on ζ; those are not part of this folder.
- A receipt proves who sealed and what was sealed; the public arithmetic and the Lean readers prove that the
  outcomes are right.
