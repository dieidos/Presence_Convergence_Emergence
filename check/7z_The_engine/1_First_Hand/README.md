# First Hand: produce from the primes

**What the engine does here.** It seals each outcome the public arithmetic has decided as an act, one per zero number,
on the trail of the prover that obtained it, and reads that trail back in a word: the engine keeps who produced
what, and every outcome it seals stays verifiable from the public pieces.

**Paper.** "The first Hand starts from the verification rectangle alone." "the engine searches, seals and transmits; public arithmetic and
Lean verify what the statements of the article rest on."

**What is done.** `write.py` re-reads the hundred pieces of zero numbers 1 to 100 (`../../9_Conclusion/90_Theorem_of_Topimatics/01_The_receipt_theorem/hundred/`): a zero number's
outcome is 1 when the 6 controls of its two pieces hold: its piece of f (count 1) and its piece of f′ (count 0)
are accepted and their bytes are the ones fingerprinted; it is −1, a refusal, when one fails. Its confidence is the
part of the 6 controls that hold. Each outcome is sealed as one act, with its confidence, on the trail of an honest
prover (outcome 1, confidence 1). An altered prover claims zero numbers 1 to 10 with pieces whose last byte is
changed; their fingerprints no longer match, and each claim is sealed with outcome −1 and confidence 5/6.

**What the engine answers** (`../expected.json`, `1_first_hand`).

| Trail | Acts | Reading of the results | Fingerprint |
|---|---|---|---|
| honest prover | 100 | Sure | `c83ccddf…` |
| altered prover | 10 | "Maybe, if…" (if: refused) | `b96a12fd…` |

The engine seals the outcomes, and its reading follows them; each of them is verifiable from the public pieces. The altered pieces are
refused by the public arithmetic (their fingerprints do not match); the engine seals that refusal, and its
reading is "Maybe, if…", its "if" the refusal. Each act carries its outcome and its confidence: the verification rectangle and the fingerprints of the
pieces stay with the public pieces, which `../2_Second_Hand/verify_outcomes.py` re-reads.
