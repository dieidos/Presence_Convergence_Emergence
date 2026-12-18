"""Public rereading of the receipt of zero number 47. Run from this folder.

The journal trace.json keeps its original (French) field names, as sealed by the engine; GLOSSARY.md translates them.
The sealed acts themselves are not published; the journal keeps their SHA-256 fingerprints.
This script recomputes the counts from the primes, redoes an independent search for the zero and checks
the decisions of the journal; the fingerprints of the acts are printed as attested."""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # sibling modules, also under python -I
_sys.path.insert(1, _os.path.join(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from fractions import Fraction
import json
from pathlib import Path

from horizontal_count_by_euler import run, search


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_counts(rank, trace):
    packet = trace["entree_commune"]
    block = packet["bloc"]
    witness, = packet["temoins"]
    low, high = map(Fraction, block["hauteurs"])
    wl, wh = map(Fraction, witness["hauteurs"])
    x, y = map(Fraction, block["abscisses"])
    require(x + y == 1 and x <= 0 and y >= 1 and 0 < low < wl < wh == high,
            "geometry incompatible with the published receipt")
    result = run(sorted({low, high, wl, wh}))
    counts = {Fraction(r["T"]): r["N"] for r in result["counts"]}
    require((counts[low], counts[wl], counts[high]) == (rank-1, rank, rank+1),
            "the primes contradict the block or its witness")
    require(witness["rang"] == rank+1 and witness["compte"] == 1 and witness["indice_copie"] == 0
            and witness["fixe"] is True and block["compte"] == 2 and block["stable"] is True
            and block["rangs"] == [rank, rank+1]
            and (block["N_bas"], block["N_haut"]) == (rank-1, rank+1),
            "the announced numbers do not match the counts")
    independent = search(rank)
    require(independent["state"] == "received", "zero not found again by the second search")


def main():
    here = Path(__file__).resolve().parent
    trace = json.loads((here / "trace.json").read_bytes())
    rank = trace["demande_externe"]["rang_absolu"]
    check_counts(rank, trace)
    for slot in ("0", "1"):
        decision = trace["actes_finaux"][slot]["recu"]["decision"]
        order = decision["mandat"]
        require((order["rang"], order["copie"]) == (rank, int(slot)), "verification rectangle substituted")
        require(decision["ordre"] == 1 and decision["rang_restant"] == rank
                and decision["copie_existe"] is (slot == "0"), "incompatible answer")
        print(f"Zero number {rank}, index {slot}: " + ("copy admitted." if slot == "0" else "copy absent."))
    print("Counts recomputed from the primes; sealed acts not published, fingerprints attested:")
    print(f"  request {trace['sha256_demande']}")
    for slot in ("0", "1"):
        e = trace["emissions"][slot]["empreintes"]
        print(f"  copy {slot}: block {e['bloc']}, witnesses {e['temoins']}, "
              f"announcement {trace['receptions'][slot]['sha256_annonce']}, "
              f"final act {trace['actes_finaux'][slot]['sha256_acte_final']}")


if __name__ == "__main__":
    main()
