"""Witnesses for pi_lower_bound / pi_upper_bound (Mathlib) at 30 decimals. Exact checks in Fraction."""
from fractions import Fraction
from mpmath import mp, mpf, sqrt, floor, ceil
mp.dps = 140
LO = Fraction(3141592653589793238462643383279, 10**30)
HI = Fraction(314159265358979323846264338328, 10**29)
N = 58
DIG = 44          # significant digits kept in e = 2 - r

def to_mp(q):
    return mpf(q.numerator) / mpf(q.denominator)

def round_e(e, up):
    """rational close to e (an mpf, 0 < e < 2) with DIG significant digits, rounded up or down"""
    from mpmath import log10
    k = DIG - int(floor(log10(e))) - 1
    scaled = e * mpf(10) ** k
    n = int(ceil(scaled)) if up else int(floor(scaled))
    return Fraction(n, 10 ** k)

def witnesses(lower):
    # lower bound of pi: r_i >= true (e rounded down); upper bound: r_i <= true (e rounded up)
    rs, r = [], Fraction(0)
    for i in range(N):
        x = sqrt(2 + to_mp(r))
        e = round_e(2 - x, up=not lower)
        nr = 2 - e
        if lower:
            assert 2 + r <= nr * nr, i
        else:
            assert nr * nr <= 2 + r, i
        rs.append((e, nr))
        r = nr
    if lower:
        assert r <= 2 - (LO / 2 ** (N + 1)) ** 2, "final lower"
    else:
        assert 2 - ((HI - Fraction(1, 4 ** N)) / 2 ** (N + 1)) ** 2 <= r, "final upper"
        assert Fraction(1, 4 ** N) <= HI
    return rs

def fmt(rs):
    out = []
    for e, r in rs:
        if r.numerator < 0:
            raise ValueError
        out.append("2-%d/%d" % (e.numerator, e.denominator))
    return out

lo, hi = fmt(witnesses(True)), fmt(witnesses(False))
def block(items):
    lines, cur = [], "    "
    for it in items:
        if len(cur) + len(it) + 2 > 98:
            lines.append(cur.rstrip()); cur = "    "
        cur += it + ", "
    lines.append(cur.rstrip().rstrip(","))
    return "\n".join(lines)
src = '''/- Second Hand (cycle C, reception); edge served: A10 (soundness of a checked reading).
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none.
Thirty decimals of `π`, by the tactics `pi_lower_bound` and `pi_upper_bound` of Mathlib (%d steps
of the sequence `√(2 + √(2 + …))`, witnesses computed outside and checked here by `norm_num`).
They make the enclosure of `1/(2π)` declared by the pieces checkable.
Working file of the box check, not imported by the proof. -/
import Mathlib

namespace BoxCheck

open Real in
theorem pi_gt_d30 : 3.141592653589793238462643383279 < π := by
  pi_lower_bound [
%s]

open Real in
theorem pi_lt_d30 : π < 3.14159265358979323846264338328 := by
  pi_upper_bound [
%s]

end BoxCheck

#print axioms BoxCheck.pi_gt_d30
#print axioms BoxCheck.pi_lt_d30
''' % (N, block(lo), block(hi))
open("PiThirty_witnesses.lean", "w", encoding="utf-8").write(src)   # pi_gt_d30 and pi_lt_d30; piOkB is added by hand in lean/PiThirty.lean
print(len(src), lo[:2], hi[-1])
