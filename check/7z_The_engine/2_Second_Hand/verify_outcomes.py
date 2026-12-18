"""The receipts' outcomes and confidences, recomputed offline (step engine_outcomes_offline): without an account,
without the network, without the engine. The seals themselves are verified online with the Risen Learning SDK
(verify_sdk.py, step engine_receipt_sdk).

Two receipts, both of version 6 and of the structure "trail" (a trail carries only outcomes), each lesson
[[confidence], mark, outcome], the mark 0 for an act and r + 1 for the rectification of the act of rank r:

- the honest trail (receipts/honest.json): for the zero numbers of the level (all hundred in the article:
  CHECK_ZERO_NUMBERS "a b", lessons a to b), each lesson is [[confidence], 0, outcome], the outcome and the confidence
  recomputed here from the public pieces of 9_Conclusion/90_Theorem_of_Topimatics/01_The_receipt_theorem (+1, and
  6 controls of 6);
- the altered trail taken up again (receipts/altered_rectified.json): its min(10, n) refused acts, [[5/6], 0, -1]
  (only the fingerprint of f falls), then their rectifications in the same order, [[1], r + 1, outcome recomputed].

The engine sealed what the arithmetic says. A confidence is compared as the engine keeps it, a 32-bit float.

    python verify_outcomes.py                          the receipts of the deposit
    python verify_outcomes.py <honest> <rectified>     other receipts, e.g. those a run of redemonstrate.py transmits
    prints one line per receipt, exit code 0 if both hold
"""
import json
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import engine_door as door  # noqa: E402


def f32(x):
    return struct.unpack("<f", struct.pack("<f", float(x)))[0]


def same(lesson, confidence, mark, outcome):
    context, m, o = lesson
    return len(context) == 1 and f32(context[0]) == f32(confidence) and m == mark and float(o) == float(outcome)


def receipt_of(path):
    receipt = json.loads(Path(path).read_text(encoding="utf-8"))["receipt"]
    if receipt.get("version") != 6 or receipt.get("structure") != "trail":
        print(f"FAIL {Path(path).name}: version {receipt.get('version')}, structure {receipt.get('structure')!r}; "
              "this check reads v6 \"trail\" receipts only")
        return None
    return receipt


def honest_holds(path):
    receipt = receipt_of(path)
    if receipt is None:
        return False
    zeros, outcomes, confidences = door.zero_numbers(), door.outcomes(), door.confidences()
    lessons = door.honest_level(receipt.get("lesson"), Path(path).name == "honest.json")
    ok = len(lessons) == len(outcomes) == len(zeros) and all(
        same(lesson, confidences[n], 0, outcomes[n]) for n, lesson in zip(sorted(outcomes), lessons))
    n = len(zeros)
    print(f"{'ok  ' if ok else 'FAIL'} {n} lessons = {n} recomputed outcomes and confidences, honest trail "
          f"(zero numbers {zeros[0]} to {zeros[-1]})")
    return ok


def rectified_holds(path, deposited):
    receipt = receipt_of(path)
    if receipt is None:
        return False
    # the deposited receipt seals zero numbers 1 to 10, whatever the level; a fresh one, the level's first min(10, n)
    ranks = list(door.DEPOSITED_ALTERED if deposited else door.altered_ranks())
    recomputed = door.outcomes(zeros=ranks)
    refused, confidences = door.altered_outcomes(ranks=ranks), door.altered_confidences(ranks=ranks)
    want = [(confidences[n], 0, refused[n]) for n in ranks] + \
           [(1.0, r + 1, recomputed[n]) for r, n in enumerate(ranks)]
    lessons = receipt["lesson"]
    ok = len(lessons) == len(want) and all(same(lesson, *w) for lesson, w in zip(lessons, want))
    k = len(ranks)
    print(f"{'ok  ' if ok else 'FAIL'} altered, taken up again: {k} refused acts, then {k} rectifications "
          f"= recomputed (zero numbers {ranks[0]} to {ranks[-1]}"
          f"{', the deposited receipt, whatever the level' if deposited else ''})")
    return ok


def main():
    honest = sys.argv[1] if len(sys.argv) > 1 else HERE / "receipts" / "honest.json"
    rectified = sys.argv[2] if len(sys.argv) > 2 else HERE / "receipts" / "altered_rectified.json"
    ok = honest_holds(honest)
    ok = rectified_holds(rectified, deposited=len(sys.argv) <= 2) and ok
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
