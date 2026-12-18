"""Convert a one-cut JSON piece of (s-1) zeta(s) to the binary format read by the Lean reader
receiveBin (Proof/6_The_C_cycle/60_Second_Hand/A10_20_BinaryPiece.lean), whose round trip is proved there.

    python binary_piece.py PIECE.json [PIECE.json ...]     -> PIECE.bin next to each

Natural n: base 128, little-endian, high bit set on every byte but the last.
Integer z: 2z if z >= 0, 2|z| - 1 if z < 0, then as a natural.
Rational q: numerator (integer), then denominator (natural >= 1), in lowest terms.
Piece: half-width, bottom, k (scale 2^k), pi_low, pi_high, top of the cut, blocks
(= blocks_per_side x subdivisions), count, number of panels (4 x blocks), then each panel:
box of f, box of f', box of the contribution, each box reLo, reHi, imLo, imHi.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path


def nat(n, out):
    if n < 0:
        raise ValueError("negative natural")
    while n >= 128:
        out.append(n % 128 + 128)
        n //= 128
    out.append(n)


def integer(z, out):
    nat(2 * z if z >= 0 else 2 * (-z) - 1, out)


def rational(q, out):
    q = Fraction(q)
    integer(q.numerator, out)
    nat(q.denominator, out)


DERIVATIVE = "d/ds[(s-1)*zeta(s)]"
DERIVATIVE_TAG = b"DZ"   # 0x44 0x5A: a piece of the derivative, read by receiveBinDeriv (tag removed, then receiveBin)
# The reader's fixed bracket of 1/(2 pi), used by the pieces that state no pi_low / pi_high (the f' pieces)
FIXED_BRACKET = (Fraction(1) / (2 * Fraction(31416, 10000)), Fraction(1) / (2 * Fraction(31415, 10000)))


def encode(piece):
    function = piece.get("function_on_contour")
    if function not in ("(s-1)*zeta(s)", DERIVATIVE):
        raise ValueError("the binary reader reads (s-1)*zeta(s) and its derivative only")
    if len(piece["contours"]) != 1:
        raise ValueError("a single cut is expected")
    if "pi_low" not in piece and function != DERIVATIVE:
        raise ValueError("a bracket of pi is expected")
    pi_low, pi_high = (piece["pi_low"], piece["pi_high"]) if "pi_low" in piece else FIXED_BRACKET
    scale = piece["scale"]
    k = scale.bit_length() - 1
    if scale != 1 << k:
        raise ValueError("scale that is not a power of two")
    cut = piece["contours"][0]
    blocks = piece["blocks_per_side"] * cut["subdivisions"]
    if len(cut["panels"]) != 4 * blocks:
        raise ValueError("inconsistent number of panels")
    out = bytearray(DERIVATIVE_TAG if function == DERIVATIVE else b"")
    rational(piece["verification_rectangle"]["half_width"], out)
    rational(piece["verification_rectangle"]["bottom"], out)
    nat(k, out)
    rational(pi_low, out)
    rational(pi_high, out)
    rational(cut["top"], out)
    nat(blocks, out)
    nat(cut["count"], out)
    nat(len(cut["panels"]), out)
    for panel in cut["panels"]:
        for box in panel:
            for value in box:
                integer(value, out)
    return bytes(out)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        path = Path(name)
        data = encode(json.loads(path.read_text(encoding="utf-8")))
        path.with_suffix(".bin").write_bytes(data)
        print(path.with_suffix(".bin").name, len(data))
