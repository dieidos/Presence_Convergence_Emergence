"""First Hand: produce from the primes, then seal.

The outcomes come from the public arithmetic (pieces of f and f' for the zero numbers of the level, 1 to 100 in the
article, read by the Lean readers). The engine receives each outcome as an act, one per zero number, on the trail of
an honest prover; an altered prover claims the first min(10, n) of them with pieces whose fingerprint no longer
matches, each refused (-1). Each act carries its confidence: the part of the 6 controls of its zero that hold (1 for
the honest prover, 5/6 for the altered one, whose fingerprint of f alone falls). The engine seals; it computes none
of the outcomes, nor their confidences.

    python write.py           writes ../out/run.json and ../out/1_first_hand.json
"""
import secrets
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import engine_door as door  # noqa: E402


def main():
    run = door.save("run.json", {"id": secrets.token_hex(4)})
    honest_out, altered_out = door.outcomes(), door.altered_outcomes()
    honest_conf, altered_conf = door.confidences(), door.altered_confidences()
    c = door.client(f"riemann-{run['id']}")
    honest, altered = door.trails(c, run)
    t0 = time.time()
    for n in sorted(honest_out):
        honest.write(outcome=honest_out[n], confidence=honest_conf[n])
    for n in sorted(altered_out):
        altered.write(outcome=altered_out[n], confidence=altered_conf[n])
    h, a = door.reading(honest.read()), door.reading(altered.read())
    if (h["acts"], a["acts"]) != (len(honest_out), len(altered_out)):
        # a trail holds exactly its acts: none twice (a call sent again), none before (a run named twice)
        sys.exit(f"the trails hold {h['acts']} and {a['acts']} acts, not {len(honest_out)} and {len(altered_out)}: "
                 "run write.py again, it names new trails")
    result = door.save("1_first_hand.json", {
        "outcomes_accepted": sum(o == 1 for o in honest_out.values()),
        "outcomes_altered_accepted": sum(o == 1 for o in altered_out.values()),
        "honest_after_sealing": h, "altered_after_sealing": a,
        "seconds": round(time.time() - t0, 1)})
    print(result)


if __name__ == "__main__":
    door.run(main)
