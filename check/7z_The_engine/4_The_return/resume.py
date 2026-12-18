"""The return: a trail taken up again by another process returns the same encoded reading.

Run it any time after 3_Third_Hand, from a new process: the fingerprint and the count of the honest trail must equal those
the First Hand read after sealing, and those of the altered trail must equal those the Third Hand read once it had
taken that trail up again.

    python resume.py          writes ../out/4_return.json
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import engine_door as door  # noqa: E402


def reading_bytes(fields):
    """Stable bytes of public reading fields, independent of JSON layout."""
    return json.dumps(fields, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def main():
    run = door.run_id()
    first = json.loads((door.OUT / "1_first_hand.json").read_text(encoding="utf-8"))
    third = json.loads((door.OUT / "3_third_hand.json").read_text(encoding="utf-8"))["altered_after_taking_up"]
    c = door.client(f"riemann-{run['id']}")
    honest, altered = door.trails(c, run)
    taken_up = altered.read()
    h, a = door.reading(honest.read()), door.reading(taken_up)
    result = door.save("4_return.json", {
        "honest": h, "altered": a,
        "honest_same_as_first_hand": reading_bytes(h) == reading_bytes(first["honest_after_sealing"]),
        "altered_same_as_third_hand": reading_bytes(dict(a, rectified=taken_up.rectified)) == reading_bytes(third)})
    print(result)
    if not (result["honest_same_as_first_hand"] and result["altered_same_as_third_hand"]):
        raise SystemExit("FAIL trail reading changed")


if __name__ == "__main__":
    door.run(main)
