# The engine, reproducible through the SDK

This folder follows the section "The engine" of the paper. The engine is reached only through the
Risen Learning SDK and its online service. This folder uses the four gestures of the Risen Learning library, “Write”, “Read”,
“Deliberate” and “Decide”, on two trails, one per prover. A trail is the sequence of one prover's acts, in the order they were sealed ("An
act, a receipt", section "The engine" of the paper); a trail carries only outcomes. The code of the engine is not published, and nothing here
contains or calls it. What this folder shows is what the service serves: sealing acts, "what if", a signed
receipt. The sealed acts themselves are not published; the receipt carries their fingerprints and their outcomes.

**The receipts.** The receipt of `2_Second_Hand/receipts/honest.json` was transmitted by the engine through the service; so was `2_Second_Hand/receipts/altered_rectified.json`, the altered trail once taken up again in step 3.
Their seals are verified online with the Risen Learning SDK (`2_Second_Hand/verify_sdk.py`, check 1); the outcomes
they seal are compared offline with the outcomes read from the public pieces (`2_Second_Hand/verify_outcomes.py`:
for each zero number, both pieces in state "accepted", with the counts 1 and 0 and the bytes their SHA-256 names;
the hundred outcomes of `honest.json` are all 1, each with the confidence 1: its 6 controls hold). The acceptance itself is recomputed from the primes by the public arithmetic
(step `hundred_receipts`, at every level) and read by Lean (step `lean_hundred_receipts`) (check 2). The service checks the seal against the engine in service,
through the SDK gesture `decide`, given the receipt (signed in with Google or Microsoft to reach it): the verification of the seal relies on that service.
The signature of a receipt is its seal: ed25519, in the field `seal`, its signer named in `signer_id`; the field `signature` is not the signature, and is often empty.

**Who does what.** The engine produces the trail: it searches, seals and transmits the hundred outcomes; the public
arithmetic and the Lean readers make each of them verifiable by anyone. They are the outcomes of the pieces of zero
numbers 1 to 100 (`../9_Conclusion/90_Theorem_of_Topimatics/01_The_receipt_theorem/hundred/`), recomputed from the primes.

**The readings.** The engine reads by precedent; with none, the reading is Silence. Its
readings are Sure, "Maybe, if…" and Silence. The honest trail reads Sure; the altered trail, whose claims are
refused (outcome −1), reads "Maybe, if…", its "if" the refusal; taken up again in step 3, it reads Sure.

**The confidence.** Each act carries the part of the 6 controls of its zero number that hold (the state, the count
and the fingerprint of the piece of f, then of f′): 1 for the honest prover, 5/6 for the altered one, whose
fingerprint of f alone falls. A ratio of two counts, no threshold set. The engine seals it and the receipt carries
it; it never enters the reading.

**Sealed through the SDK.** The receipts `2_Second_Hand/receipts/honest.json` and `altered_rectified.json`, and the engine's answers
`expected.json` (zero numbers 1 to 100), are sealed by the engine in service through the Risen Learning SDK. Anyone can seal them again through
the SDK, with an ordinary Google or Microsoft sign-in, from this folder: `python redemonstrate.py` compares the engine's new
answers with `expected.json`, the reference of zeros 1 to 100; `python redemonstrate.py --write-expected` writes them over
that file, and `sha256sum -c SHA256SUMS` then reports it as changed if they differ.

## Three ways to check

| Check | What you need | Command |
|---|---|---|
| 1. Verified online with the SDK | `pip install risen-learning`, a sign-in with Google or Microsoft, as for any data scientist; the network | `python 2_Second_Hand/verify_sdk.py` |
| 2. Replay the arithmetic | see [Environment](../../README.md#environment) | `python ../check.py short` (step `engine_outcomes_offline`: offline, without the SDK) |
| 3. Re-demonstrate with the engine | `pip install risen-learning`, a sign-in with Google or Microsoft, as for any data scientist; the network | `python redemonstrate.py` (one sign-in; your trails are your own); also step `engine_replay` of `python ../check.py long`, not run with `--no-sdk` |

Check 1 asks the service whether the transmitted receipt was sealed by the engine of this service and not altered,
checks that the outcomes it seals, one per act (its field `lesson`), are exactly the hundred outcomes read
from the public pieces, and that a forged copy is refused; `2_Second_Hand/verify_outcomes.py` makes the same
comparison offline, with Python alone, for the outcomes and the confidences of both receipts.
Check 3 runs the three steps and the read-back against the engine, compares its answers with `expected.json`, then has
the two receipts it was handed verified online as check 1 does.
Check 3 compares four blocks of readings with the reference, excluding the transmission metadata
(`transmitted`). It verifies the fresh seals online. It does not compare the fresh receipt files byte for byte
with the deposited files. A trail fingerprint identifies a sequence of acts, not a JSON file. The seal links
the outcomes to the signing key. It neither dates the run nor identifies the pieces. Checks 1 and 2 link
the outcomes to the public pieces by recomputation.

**Replay scope.** The [level files](../levels/) define the zero range `[a, b]` passed by `check.py` as
`CHECK_ZERO_NUMBERS`. Checks 1 and 2 compare lessons a through b of the deposited receipt with the
corresponding public pieces. For the article’s full range, check 3 compares two fresh trails with
`expected.json` (100 acts for the honest prover and 10 for the altered prover).

## Along the paper

| Subsection of "The engine" | Statement of the paper | Folder | Gesture |
|---|---|---|---|
| First Hand: produce from the primes | "The first Hand starts from the verification rectangle alone." | [`1_First_Hand/`](1_First_Hand/README.md) | Write: one act per zero number, on two trails |
| Second Hand: receive, test, transmit | "It refuses an altered piece." "An altered digit breaks the seal." | [`2_Second_Hand/`](2_Second_Hand/README.md) | Read; Decide: the receipt handed on, then a receipt verified, online |
| Third Hand: take up again for an imposed request | "The third Hand receives a request it has not chosen and has at its disposal what the first two have left." | [`3_Third_Hand/`](3_Third_Hand/README.md) | Read, with acts left out or supposed; Deliberate: does a fingerprint belong to a trail; Decide (`erratum`): the refused acts taken up again |
| The return | "Rereading by another process, through the SDK" | [`4_The_return/`](4_The_return/README.md) | Compare encoded trail readings in a new process |
| Limits | "The authentication of the issuer of an act remains to be established." | [`5_Limits/`](5_Limits/README.md) | Decide (a receipt verified): the seal, checked by the service |

"The engine, theorem by theorem" and "The engine in the receipt theorem" have no folder: the first lists
measurements of the engine's organs, which the service does not serve; the second is proved in Lean and
recomputed by the public arithmetic of `../9_Conclusion/90_Theorem_of_Topimatics/01_The_receipt_theorem/`.

## Statement by statement

| Id | Statement | Status | Lean | Replay | Figures |
|---|---|---|---|---|---|
| <a id="E.1.1"></a>E.1.1 | Knowing how to say no | Implementation | — | — | — |
| <a id="E.1.2"></a>E.1.2 | Corroborated computations | Implementation | — | [14_An_arithmetic_request_for_the_Hand/cohomology_transmission_check.py](../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/cohomology_transmission_check.py); steps: `cohomology_transmission`, `replay_anchored_moments_102_103`, `replay_cell_13_23`, `replay_control_window_99_105`, `replay_cubic_99_107`, `replay_cut_103`, `replay_cut_54_60`, `replay_cut_6_22`, `replay_disk_101_82`, `replay_disk_2533_25`, `replay_pivots_1024`, `replay_pivots_4096`, `replay_refinement_13_29`, `replay_schur_99_107`, `replay_signed_midpoint_99_105`, `replay_tile_171` | — |
| <a id="E.2.1"></a>E.2.1 | Transmitting without loss | Implementation | — | [2_Second_Hand/](2_Second_Hand/README.md); steps: `engine_outcomes_offline`, `engine_receipt_sdk` | — |
| <a id="E.3.1"></a>E.3.1 | What the acquired knowledge changes in the next gesture | Implementation | `count_independent_of_budget` ([A10_12_AliciaReceiptConverse.lean](../../proof/Proof/6_The_C_cycle/60_Second_Hand/A10_12_AliciaReceiptConverse.lean)) | — | — |

## Files

| File | Role |
|---|---|
| `engine_door.py` | shared: the 6 controls of each zero number re-read from the public pieces, hence its outcome and its confidence; the client, the two trails |
| `redemonstrate.py` | check 3: the three steps and the read-back, compared with `expected.json`; the two fresh receipts verified |
| `expected.json` | the engine's answers to compare with |
| `2_Second_Hand/receipts/honest.json` | the receipt sealed by the engine for the hundred zero numbers: its seal verified online through the SDK (`verify_sdk.py`, step `engine_receipt_sdk`), its outcomes and confidences compared offline with those read from the public pieces (`verify_outcomes.py`, step `engine_outcomes_offline`); one changed byte breaks the seal |
| `2_Second_Hand/receipts/altered_rectified.json` | the receipt of the altered trail taken up again: its 10 refused acts (−1, confidence 5/6), still written, then their 10 rectifications (mark r + 1, the recomputed outcome); verified as `honest.json` is |
| `out/` | written by a run of check 3; not part of the deposit |
