# Third Hand: take up again for an imposed request

**What the engine does here.** It answers the question "What if?" without writing anything: what its
reading of a trail would become with acts taken away or added, and whether a fingerprint belongs to a trail. The
engine reads by precedent; with none, the reading is Silence. Then it takes up again
what was refused: a false act stays written, followed by its rectification.

**Paper.** "The third Hand receives a request it has not chosen and has at its disposal what the first two
have left." The library serves "the question “What if?”".

**What is done.** `read_and_deliberate.py` asks the engine, without writing anything, what its reading would become:
- on the honest prover's trail, with 95 of the 100 acts removed;
- on the altered prover's trail, with 12 accepted acts added (the engine admits at most 12 supposed acts);
- on the altered prover's trail, with its 10 refused acts left out and the 10 recomputed outcomes supposed;
then compares the honest prover's fingerprint with each trail.

Then it takes the altered trail up again (Decide, `erratum`): each of its 10 refused acts is rectified, rank by rank,
by the outcome the public arithmetic gives for its zero number. The refused acts stay written and stop counting;
the rectifications are sealed after them. The engine then transmits the receipt of the trail so taken up again,
written by a run of yours to `../out/receipt_rectified.json`; the one of the deposit is
`../2_Second_Hand/receipts/altered_rectified.json`.

**What the engine answers** (`../expected.json`, `3_third_hand`).

| Question | Answer |
|---|---|
| honest trail, 95 acts removed | still Sure: five accepted outcomes keep the reading |
| altered trail, 12 accepted acts added | Sure: with these acts the engine finds a precedent |
| was anything written? | no: fingerprints and counts unchanged |
| honest fingerprint against the honest trail | belongs to the trail |
| honest fingerprint against the altered trail | does not belong to the trail |
| altered trail, its 10 refused acts left out, the recomputed outcomes supposed | Sure: the reading of the trail taken up again |
| altered trail, its 10 refused acts taken up again | Sure; zero numbers 1 to 10 rectified (ranks 0 to 9), 20 acts written |

**The 10 refused acts of the altered trail.**

| Zero number | Rank | Outcome | Confidence | Rectified outcome |
|---|---|---|---|---|
| 1 | 0 | −1 | 5/6 | +1 |
| 2 | 1 | −1 | 5/6 | +1 |
| 3 | 2 | −1 | 5/6 | +1 |
| 4 | 3 | −1 | 5/6 | +1 |
| 5 | 4 | −1 | 5/6 | +1 |
| 6 | 5 | −1 | 5/6 | +1 |
| 7 | 6 | −1 | 5/6 | +1 |
| 8 | 7 | −1 | 5/6 | +1 |
| 9 | 8 | −1 | 5/6 | +1 |
| 10 | 9 | −1 | 5/6 | +1 |
