"""Third Hand: take up again. The question "What if?"

Asks the engine, without writing anything, what its reading of each trail would become if acts were removed
or added, then confronts the fingerprint of one trail with the other. Then takes the altered trail up again: each of its
refused acts is rectified (Decide, `erratum`) by the outcome recomputed from the public arithmetic. A false act is
taken up, not erased: it stays written and stops counting; its rectification is sealed after it. Last, the engine
transmits the receipt of the altered trail so rectified.

    python read_and_deliberate.py   writes ../out/3_third_hand.json and ../out/receipt_rectified.json
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import engine_door as door  # noqa: E402


def main():
    run = door.run_id()
    c = door.client(f"riemann-{run['id']}")
    honest, altered = door.trails(c, run)
    before = honest.read()
    keep_5 = honest.read(omissions=range(0, max(len(door.zero_numbers()) - 5, 0)))   # all acts but the last 5
    add_12 = altered.read(hypothesis=[1] * 12)   # the engine admits at most 12 supposed acts
    after = honest.read()
    result = {
        "honest_keep_5": {"after": keep_5.after, "acts": keep_5.acts},
        "altered_add_12_accepted": {"after": add_12.after, "acts": add_12.acts},
        "nothing_written": before.fingerprint == after.fingerprint and before.acts == after.acts,
        "confront_honest_fingerprint_with_honest_path": honest.deliberate(fingerprint=before.fingerprint, acts=before.acts),
        "confront_honest_fingerprint_with_altered_path": altered.deliberate(fingerprint=before.fingerprint, acts=before.acts)}
    recomputed = door.outcomes()
    ranks = list(door.altered_ranks())
    # before any rectification: the altered trail with its refused acts left out, the recomputed outcomes supposed
    supposed = altered.read(omissions=range(len(ranks)), hypothesis=[recomputed[n] for n in ranks])
    result["altered_refused_left_out_recomputed_supposed"] = {"after": supposed.after, "acts": supposed.acts}
    # take up again: the altered acts, rank by rank, rectified by the outcome the public arithmetic gives
    for rank, n in enumerate(ranks):
        altered.decide(erratum=(rank, recomputed[n]))
    taken_up = altered.read()
    receipt = altered.decide()["receipt"]
    door.save("receipt_rectified.json", {"receipt": receipt})
    result["altered_after_taking_up"] = dict(door.reading(taken_up), rectified=taken_up.rectified)
    print(door.save("3_third_hand.json", result))


if __name__ == "__main__":
    door.run(main)
