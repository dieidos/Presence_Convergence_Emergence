"""The budget of a piece, learned or blind: the public arms of the protocol of 2026-11-20.

    python learned_budget.py FOLDER

Verification rectangles: the bands found by the zero-number series (results/zero_series_1_60), half-width 1/8, cut at
the middle of the band. Training: bands of zero numbers 1 to 30; test: the other bands of zero numbers 31
to 60. Arms A (blind doubling), B (median of training), C (nearest raw precedent),
F (perfect, known afterwards). Every piece is verified; the counts must agree across arms.
Writes one JSON per arm and a summary.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import json
import os
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

from generic_piece import BLOCKS, generate, verify

HERE = Path(__file__).resolve().parent
CEILING = Fraction(150)


def mandates():
    rows = [json.loads(l) for l in (HERE / "results/zero_series_1_60/survey_blessing.jsonl")
            .read_text(encoding="utf-8").splitlines() if l.strip()]
    seen, train, test = set(), [], []
    for r in rows:
        lo, hi = (Fraction(x) for x in r["band"])
        if (lo, hi) in seen:
            continue
        seen.add((lo, hi))
        if hi > CEILING:
            continue
        mid = (lo + hi) / 2
        m = {"half_width": "1/8", "bottom": str(lo), "top": str(hi),
             "cuts": [str(mid), str(hi)], "blocks_per_side": BLOCKS}
        (train if r["zero_number"] <= 30 else test).append(m)
    return train, test


def run(mandate, start_at=None):
    costs = []
    t = time.perf_counter()
    try:
        piece = generate(mandate, costs, start_at=start_at)
    except ValueError as error:
        return {"verification_rectangle": mandate, "state": "undecided", "reason": str(error)[:120],
                "seconds": round(time.perf_counter() - t, 2)}
    counts = verify(piece)
    contours = costs[1:]
    return {"verification_rectangle": mandate, "state": "accepted", "counts": counts,
            "proposed": start_at or {}, "contours": contours,
            "panels_computed": sum(c["panels_computed"] for c in contours),
            "seconds": round(time.perf_counter() - t, 2)}


def features(mandate, cut):
    lo, cut = Fraction(mandate["bottom"]), Fraction(cut)
    return float((lo + cut) / 2), float(cut - lo)


def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    train, test = mandates()
    summary = {"training": len(train), "test": len(test)}
    a_train = [run(m) for m in train]
    (out / "training_A.json").write_text(json.dumps(a_train, ensure_ascii=False, indent=1), encoding="utf-8")
    bank = [(features(r["verification_rectangle"], c["cut"]), c["subdivisions"])
            for r in a_train if r["state"] == "accepted" for c in r["contours"]]
    summary["training_panels"] = sum(r.get("panels_computed", 0) for r in a_train)
    median = int(2 ** round(statistics.median([b.bit_length() - 1 for _, b in bank]))) if bank else 1

    def nearest(m, cut):
        h, l = features(m, cut)
        return min(bank, key=lambda e: (e[0][0] - h) ** 2 + (10 * (e[0][1] - l)) ** 2)[1]

    # Arms D and E: the engine's proposals for the test cuts, read from its answer when present.
    cuts = [(m, c) for m in test for c in m["cuts"]]
    learned = {}
    answer_file = out / "engine_answer.json"
    if answer_file.is_file():
        answer = json.loads(answer_file.read_text(encoding="utf-8"))
        for arm in ("D_memory", "E_permuted"):
            logs = answer[arm]["log2_budget"]
            props = {}
            for (m, c), x in zip(cuts, logs):
                props.setdefault(json.dumps(m), {})[c] = int(2 ** min(10, max(0, round(x))))
            learned[arm] = props

    arms = {
        "A_blind": lambda m: None,
        "B_constant": lambda m: {c: median for c in m["cuts"]},
        "C_raw_precedent": lambda m: {c: nearest(m, c) for c in m["cuts"]},
    }
    for arm, props in learned.items():
        arms[arm] = lambda m, props=props: props[json.dumps(m)]
    results = {}
    for name, rule in arms.items():
        proposals = [rule(m) for m in test]           # written before any attempt of this arm
        (out / f"proposals_{name}.json").write_text(json.dumps(proposals), encoding="utf-8")
        results[name] = [run(m, p) for m, p in zip(test, proposals)]
    perfect = [{c["cut"]: c["subdivisions"] for c in r["contours"]} if r["state"] == "accepted" else None
               for r in results["A_blind"]]
    results["F_perfect"] = [run(m, p) if p else {"verification_rectangle": m, "state": "undecided"} for m, p in zip(test, perfect)]
    for name, rs in results.items():
        (out / f"test_{name}.json").write_text(json.dumps(rs, ensure_ascii=False, indent=1), encoding="utf-8")
        ok = [r for r in rs if r["state"] == "accepted"]
        summary[name] = {"accepted": len(ok), "undecided": len(rs) - len(ok),
                         "panels_computed": sum(r["panels_computed"] for r in ok),
                         "seconds": round(sum(r["seconds"] for r in rs), 1)}
    base = {json.dumps(r["verification_rectangle"]): r.get("counts") for r in results["A_blind"]}
    summary["identical_counts"] = all(r.get("counts") == base[json.dumps(r["verification_rectangle"])]
                                      for rs in results.values() for r in rs if r["state"] == "accepted")
    summary["median_budget"] = median
    (out / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
