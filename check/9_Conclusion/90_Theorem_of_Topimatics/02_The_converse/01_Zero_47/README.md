# Zero number 47

The receipt of zero number 47, imposed by its number alone, reread in public; and its check in Lean.

## The replay of the two Hands

- `verify_zero_47.py`: the public rereading of the receipt of zero number 47;
- `trace.json`: the journal of the two Hands; `GLOSSARY.md`: the English meaning of its field names.

The counts are computed from the prime powers by the shared library of this section (`../_library/horizontal_count_by_euler.py`, `../_library/certify_cell_by_euler.py`).

`trace.json` keeps its original field names, which are French, as sealed by the engine. Everything else is in English. The sealed acts of the engine are not published: `trace.json` keeps their SHA-256 fingerprints, and the protocol of the two Hands is attested by these fingerprints.

You need Python 3 and python-flint (tested with Python 3.13 and python-flint 0.9.0). No network access is needed. From this folder:

    python verify_zero_47.py

The program recomputes from the primes the counts at the edges of the block and of its witness, redoes an independent search for the zero, and checks the decisions recorded in the journal. It prints the answer for the copy of index 0 (admitted) and for the copy of index 1 (absent), then the fingerprints of the sealed acts. It does not check the acts themselves, which are not published, nor the identity of their issuer.

## The check in Lean

- `data/request_zero_47.json`: the request, the zero number alone;
- `lean_check_47.py`: recomputes from the primes the contours of the block and of its precedent, then has Lean read them (`Zero47Check.lean`); the expected outputs are in `results/`;
- `zero_47_by_remainder.md`: what the second Hand deduces, and the transmission by remainder (`transmit_zero_by_remainder.py`).
