"""Python reference of VerifyBoxes, with the parameters of the kernel test.

For each panel of a piece it computes what the kernel verifier will compute, and says in advance whether the
box holds, with its margin. It proves nothing by itself: it tells whether the parameters suffice before the
kernel runs.

    python kernel_boxes_reference.py PIECE.json [PIECE.json ...]      the kernel's design (term-by-term tail)
    python kernel_boxes_reference.py --circle PIECE.json ...          the earlier variant (Cauchy bound on a circle)

The method, per piece and per panel [c - h/2, c + h/2]:
- F = (s-1) zeta(s) for an f piece, F = d/ds[(s-1) zeta(s)] for an f' piece (function_on_contour).
- F = G + E, with G the main part of Euler-Maclaurin of even order m and cutoff N:
  zeta(s) = sum_{n<N} n^-s + N^(1-s)/(s-1) + N^-s/2 + sum_{j<=m/2} B_2j/(2j)! (s)_(2j-1) N^(-s-2j+1) + R,
  so (s-1) zeta(s) = (s-1) sum + N^(1-s) + (s-1) N^-s/2 + (s-1) sum_j ... + (s-1) R.
  |R| <= B(s) = prod_{i<m}|s+i| * 2/(2 pi)^m * (pi^2/6) * (N^-(sigma+m) + N^(1-sigma-m)/(sigma+m-1)).
  (m, N): m even, m <= 40, minimising N + m/2 under |s-1| B(s) <= 1e-6 on the rectangle enlarged by 3/4,
  sigma >= 1/2 - w - 3/4, t from bottom - 3/4 to top + 1 (bounded in ball arithmetic over that region).
- Taylor coefficients a_k of G at the centre c (ball series, P = 96 bits).
- S: a bound of |G| (and of |G'| for f') on the disk D(c, r), r = 1/4, by ball evaluation on a box holding
  the disk; eps: a bound of |E| = |s-1| B on that disk.
- Value on the panel: the exact range of the quadratic part a0 + a1 h u + a2 h^2 u^2, u in [-1/2, 1/2],
  plus the Cauchy tail sum_{k>=3} S (|h|/2r)^k, plus eps. Derivative: the quadratic part of G' (a1, 2 a2,
  3 a3), its Cauchy tail, plus eps / (r - |h|/2). For an f' piece, one order more (G' and G'').
- The test: each enclosure must lie inside the published box (integers at the scale 2^48).
Margin of a box = the smallest gap between the enclosure and an edge, relative to the box width (>= 0: holds).
"""
import json
import sys
from fractions import Fraction

from flint import acb, acb_series, arb, ctx, fmpq

P = 96
R_DISK = Fraction(1, 4)
TARGET = arb("1e-6")
M_MAX = 40


def q(x):
    x = Fraction(x)
    return arb(x.numerator) / x.denominator


def B_remainder(s, m, N):
    """Upper bound (arb) of |R| at s (a ball): the Euler-Maclaurin remainder of order m and cutoff N."""
    pw = arb(1)
    for i in range(m):
        pw *= abs(s + i)
    sigma = s.real
    Na = arb(N)
    tail = Na ** (-(sigma + m)) + Na ** (1 - sigma - m) / (sigma + m - 1)
    return pw * 2 / (2 * arb.pi()) ** m * arb.pi() ** 2 / 6 * tail


def choose(w, lo, top):
    """(m, N) minimising N + m/2 with |s-1| B <= 1e-6 on the enlarged rectangle."""
    sig_lo, sig_hi = q(Fraction(1, 2) - w - Fraction(3, 4)), q(Fraction(1, 2) + w + Fraction(3, 4))
    t_lo, t_hi = q(Fraction(lo) - Fraction(3, 4)), q(Fraction(top) + 1)
    region = acb(sig_lo.union(sig_hi), t_lo.union(t_hi))
    best = None
    for N in range(2, 400):
        if best is not None and N >= best[0]:
            break
        for m in range(2, M_MAX + 1, 2):
            if best is not None and N + m / 2 >= best[0]:
                break
            if (region.real + m - 1).lower() <= 0:
                continue
            bound = abs(region - 1) * B_remainder(region, m, N)
            if bound.upper() <= TARGET.upper():
                best = (N + m / 2, m, N)
                break
    if best is None:
        raise ValueError("no (m, N) with m <= 40")
    return best[1], best[2]


def G_series(c, m, N, order):
    """Taylor series of G = (s-1) * main part, at s = c (an acb, possibly a ball), up to `order`."""
    s = acb_series([c, 1], prec=order + 1)
    one = acb_series([acb(1)], prec=order + 1)
    total = acb_series([acb(0)], prec=order + 1)
    for n in range(1, N):
        total += acb(n) ** (-s)
    NN = acb(N)
    z = total + NN ** (-s) / 2
    rising = s                                    # (s)_1
    for j in range(1, m // 2 + 1):
        b = fmpq.bernoulli(2 * j)
        coef = acb(arb(b.p) / b.q) / acb(arb.fac_ui(2 * j))
        z += coef * rising * NN ** (-s - (2 * j - 1))
        rising = rising * (s + (2 * j - 1)) * (s + 2 * j)
    return (s - one) * z + NN ** (one - s)


CIRCLE = 48


def circle_bounds(c, r, m, N):
    """Upper bounds of |G| and |G'| on the circle |s - c| = r (hence on the disk, by the maximum principle),
    by ball evaluation on CIRCLE small squares covering the circle."""
    half = r * arb.sin_pi(arb(1) / CIRCLE) * 1.01            # half-chord of an arc, slightly enlarged
    sv, sd = arb(0), arb(0)
    for k in range(CIRCLE):
        theta = 2 * arb.pi() * k / CIRCLE
        z = c + acb(r * theta.cos(), r * theta.sin())
        ball = acb(z.real + arb(0, half), z.imag + arb(0, half))
        a = coeffs(G_series(ball, m, N, 2), 3)
        sv = sv.union(abs(a[0])) if k else abs(a[0])
        sd = sd.union(abs(a[1])) if k else abs(a[1])
    return sv.upper(), sd.upper()


K_MAX = 16
TAIL_SHARE = Fraction(1, 200)      # the Taylor tail at most 0.5 % of the box width


def taylor_tails(A, hh, qq, S, r, box_w):
    """Smallest order K (3 <= K <= K_MAX) whose tails are at most TAIL_SHARE of the box width.
    Value: sum_{3<=k<=K} |a_k| hh^k + S q^(K+1)/(1-q). Derivative: sum_{4<=k<=K} k |a_k| hh^(k-1)
    + (S/r) ((K+1) q^K - K q^(K+1)) / (1-q)^2 (Cauchy on the circle of radius r beyond K)."""
    h = arb(hh)
    for K in range(3, K_MAX + 1):
        tv = sum((abs(A[k]) * h ** k for k in range(3, K + 1)), arb(0)) + S * qq ** (K + 1) / (1 - qq)
        td = sum((k * abs(A[k]) * h ** (k - 1) for k in range(4, K + 1)), arb(0))             + S / r * ((K + 1) * qq ** K - K * qq ** (K + 1)) / (1 - qq) ** 2
        if max(tv.upper(), td.upper()) <= q(box_w * TAIL_SHARE).upper() or K == K_MAX:
            return K, tv, td


def coeffs(series, n):
    c = series.coeffs()
    return c + [acb(0)] * (n - len(c))


def quad_range(c0, c1, c2):
    """Ball holding c0 + c1 u + c2 u^2 for real u in [-1/2, 1/2] (c0, c1, c2 real balls), exact range of the
    midpoints plus the radii."""
    m0, m1, m2 = (float(x.mid()) for x in (c0, c1, c2))
    pts = [-0.5, 0.5]
    if m2 != 0:
        v = -m1 / (2 * m2)
        if -0.5 < v < 0.5:
            pts.append(v)
    vals = [m0 + m1 * u + m2 * u * u for u in pts]
    rad = float(c0.rad()) + float(c1.rad()) / 2 + float(c2.rad()) / 4
    lo, hi = min(vals), max(vals)
    return arb(lo).union(arb(hi)) + arb(0, rad + 1e-30 * (abs(lo) + abs(hi) + 1))


def enclose(a0, a1, a2, h, extra):
    """Enclosure (re ball, im ball) of a0 + a1 (u h) + a2 (u h)^2, u in [-1/2, 1/2], widened by `extra`."""
    b1, b2 = a1 * h, a2 * h * h
    re = quad_range(a0.real, b1.real, b2.real) + arb(0, extra)
    im = quad_range(a0.imag, b1.imag, b2.imag) + arb(0, extra)
    return re, im


def margin(ball, lo_int, hi_int, scale):
    lo, hi = Fraction(lo_int, scale), Fraction(hi_int, scale)
    width = hi - lo
    gap_lo = (ball.lower() - q(lo))
    gap_hi = (q(hi) - ball.upper())
    g = min(float(gap_lo.lower()), float(gap_hi.lower()))
    return g / float(width) if width else float("-inf")


# ---- the kernel's design: term-by-term exponential tail ---------------------------------------------
from flint import acb_poly


def em_terms(m, N):
    """G = sum_{1<=n<N} (s-1) n^-s + q_N(s) N^-s, as a list of (polynomial in s as a function, b).
    q_N(s) = N + (s-1)/2 + sum_{1<=j<m} B_(j+1)/(j+1)! (s-1) prod_{i<j}(s+i) N^-j  (sign checked against zeta)."""
    coefs = []
    for j in range(1, m):
        bj = fmpq.bernoulli(j + 1)
        if bj != 0:
            coefs.append((j, acb(arb(bj.p) / bj.q) / acb(arb.fac_ui(j + 1)) * acb(N) ** (-j)))

    def q_N(x):                       # x: acb_poly in v (s = c + v) or acb
        out = x * 0 + N + (x - 1) * acb(0.5)
        for j, cf in coefs:
            pw = x * 0 + 1
            for i in range(j):
                pw = pw * (x + i)
            out = out + cf * (x - 1) * pw
        return out
    return [(lambda x: x - 1, n) for n in range(1, N)] + [(q_N, N)]


def ex_poly(L, K):
    """Ex_K(-v L) = sum_{k<K} (-v L)^k / k!, as an acb_poly in v."""
    c, out = acb(1), []
    for k in range(K):
        out.append(c)
        c = c * (-L) / (k + 1)
    return acb_poly(out)


def pabs_ub(poly, hh):
    """sup over |v| <= hh of |poly(v)|, bounded as the kernel does: sum_k |a_k| hh^k (Horner on the moduli)."""
    total, x = arb(0), arb(hh)
    for a in reversed(poly.coeffs()):
        total = total * x + abs(a)
    return total


MIN_MARGIN = 0.001      # at least 0.1 % of the box width at K_min + 2 (pabsUB and (K+1)/(K! K) exact)


def exp_tail(x, K):
    """Bound of |exp(w) - Ex_K(w)| for |w| <= x <= 1 (Complex.exp_bound): x^K (K+1)/(K! K)."""
    return x ** K * (K + 1) / (arb.fac_ui(K) * K)


def termwise(c, hh, m, N, K, derivative):
    """Polynomial Q(v) (approximant of F at s = c + v) and the bounds e_value, e_derivative on |v| <= hh."""
    v = acb_poly([c, 1])                         # s = c + v
    ball = acb(c.real + arb(0, hh), c.imag + arb(0, hh))
    Q = acb_poly([0])
    e_val, e_der = arb(0), arb(0)
    for qf, b in em_terms(m, N):
        L = arb(b).log()
        x = arb(hh) * L
        if x.upper() > 1:
            raise ValueError("|v| log b > 1: panel too long for Complex.exp_bound")
        qs = qf(v)                               # q(c + v), polynomial in v
        if derivative:                           # the term of G': (q' - L q) b^-s
            qs = qs.derivative() - L * qs
        bc = acb(b) ** (-c)
        Q = Q + qs * bc * ex_poly(L, K)
        qb = pabs_ub(qs, hh)                     # Horner on the moduli, as the kernel (pabsUB)
        dq = pabs_ub(qs.derivative(), hh)
        ab = abs(bc)
        e_val += abs(qb) * ab * exp_tail(x, K)
        e_der += (abs(dq) * ab * exp_tail(x, K) + L * abs(qb) * ab * exp_tail(x, K - 1))
    return Q, e_val, e_der


def poly_enclose(Q, h, hh, extra):
    """Enclosure of Q(u h), u in [-1/2, 1/2]: exact range of the quadratic part plus sum_{j>=3} |Q_j| hh^j."""
    co = Q.coeffs() + [acb(0)] * 3
    rest = sum((abs(co[j]) * arb(hh) ** j for j in range(3, len(co))), arb(0))
    return enclose(co[0], co[1], co[2], h, (rest + extra).upper())


def check_piece_termwise(path):
    piece = json.loads(open(path, encoding="utf-8").read())
    derivative = piece["function_on_contour"].startswith("d/ds")
    scale = piece["scale"]
    rect = piece.get("verification_rectangle") or piece["mandate"]
    w, lo = Fraction(rect["half_width"]), Fraction(rect["bottom"])
    cut = piece["contours"][0]
    top = Fraction(cut["top"])
    ctx.prec = P
    m, N = choose(w, lo, top)
    n = piece["blocks_per_side"] * cut["subdivisions"]
    corners = [acb(q(Fraction(1, 2) - w), q(lo)), acb(q(Fraction(1, 2) + w), q(lo)),
               acb(q(Fraction(1, 2) + w), q(top)), acb(q(Fraction(1, 2) - w), q(top))]
    r = q(R_DISK)
    worst, fails, k, Ks = float("inf"), 0, 0, []
    for side in range(4):
        a, b = corners[side], corners[(side + 1) % 4]
        h = (b - a) / n
        hh = float(abs(h).upper()) / 2
        for j in range(n):
            panel = cut["panels"][k]
            k += 1
            c = a + h * (j + arb(1) / 2)
            disk = acb(c.real + arb(0, r), c.imag + arb(0, r))
            eps = (abs(disk - 1) * B_remainder(disk, m, N)).upper()
            if derivative:
                eps_v, eps_d = eps / (r - hh), 2 * eps / (r - hh) ** 2
            else:
                eps_v, eps_d = arb(eps), eps / (r - hh)
            def at(K):
                Q, ev, ed = termwise(c, hh, m, N, K, derivative)
                val = poly_enclose(Q, h, hh, (ev + eps_v).upper())
                der = poly_enclose(Q.derivative(), h, hh, (ed + eps_d).upper())
                return min(margin(val[0], panel[0][0], panel[0][1], scale), margin(val[1], panel[0][2], panel[0][3], scale),
                           margin(der[0], panel[1][0], panel[1][1], scale), margin(der[1], panel[1][2], panel[1][3], scale))
            best = None
            for K in range(2, K_MAX + 1):
                best = (K, at(K))
                if best[1] >= 0:
                    break
            Ks.append(best[0])
            fails += best[1] < 0
            # the margin with two more terms than the smallest passing K: the room the slack leaves
            worst = min(worst, at(min(best[0] + 2, K_MAX)))
    return {"piece": path.replace("\\", "/").split("/")[-1], "method": "termwise", "function": "f'" if derivative else "f",
            "m": m, "N": N, "K_max_used": max(Ks), "K_mean": round(sum(Ks) / len(Ks), 2), "panels": k,
            "fail": fails, "worst_margin_K_plus_2": round(worst, 6)}


def contour_holds(derivative, w, lo, top, blocks_per_side, subdivisions, panels, scale):
    """True when every panel of the contour passes the kernel's test (smallest K <= K_MAX), else False.
    For the producer: a contour is emitted only if the boxes it publishes will be accepted."""
    saved = ctx.prec
    ctx.prec = P
    try:
        w, lo, top = Fraction(w), Fraction(lo), Fraction(top)
        m, N = choose(w, lo, top)
        n = blocks_per_side * subdivisions
        corners = [acb(q(Fraction(1, 2) - w), q(lo)), acb(q(Fraction(1, 2) + w), q(lo)),
                   acb(q(Fraction(1, 2) + w), q(top)), acb(q(Fraction(1, 2) - w), q(top))]
        r = q(R_DISK)
        k = 0
        for side in range(4):
            a, b = corners[side], corners[(side + 1) % 4]
            h = (b - a) / n
            hh = float(abs(h).upper()) / 2
            for j in range(n):
                panel = panels[k]
                k += 1
                c = a + h * (j + arb(1) / 2)
                disk = acb(c.real + arb(0, r), c.imag + arb(0, r))
                eps = (abs(disk - 1) * B_remainder(disk, m, N)).upper()
                eps_v, eps_d = (eps / (r - hh), 2 * eps / (r - hh) ** 2) if derivative else (arb(eps), eps / (r - hh))
                def at(K):
                    Q, ev, ed = termwise(c, hh, m, N, K, derivative)
                    val = poly_enclose(Q, h, hh, (ev + eps_v).upper())
                    der = poly_enclose(Q.derivative(), h, hh, (ed + eps_d).upper())
                    return min(margin(val[0], panel[0][0], panel[0][1], scale), margin(val[1], panel[0][2], panel[0][3], scale),
                               margin(der[0], panel[1][0], panel[1][1], scale), margin(der[1], panel[1][2], panel[1][3], scale))
                try:
                    K = next((K for K in range(2, K_MAX + 1) if at(K) >= 0), None)
                    if K is None or at(min(K + 2, K_MAX)) < MIN_MARGIN:
                        return False
                except ValueError:
                    return False
        return True
    finally:
        ctx.prec = saved


def check_piece(path):
    piece = json.loads(open(path, encoding="utf-8").read())
    derivative = piece["function_on_contour"].startswith("d/ds")
    scale = piece["scale"]
    rect = piece.get("verification_rectangle") or piece["mandate"]
    w, lo = Fraction(rect["half_width"]), Fraction(rect["bottom"])
    cut = piece["contours"][0]
    top = Fraction(cut["top"])
    ctx.prec = P
    m, N = choose(w, lo, top)
    n = piece["blocks_per_side"] * cut["subdivisions"]
    corners = [acb(q(Fraction(1, 2) - w), q(lo)), acb(q(Fraction(1, 2) + w), q(lo)),
               acb(q(Fraction(1, 2) + w), q(top)), acb(q(Fraction(1, 2) - w), q(top))]
    r = q(R_DISK)
    worst, fails, k, Ks = float("inf"), 0, 0, []
    for side in range(4):
        a, b = corners[side], corners[(side + 1) % 4]
        h = (b - a) / n
        hh = float(abs(h).upper()) / 2
        qq = arb(hh) / r
        for j in range(n):
            panel = cut["panels"][k]
            k += 1
            c = a + h * (j + arb(1) / 2)
            disk = acb(c.real + arb(0, r), c.imag + arb(0, r))
            eps = (abs(disk - 1) * B_remainder(disk, m, N)).upper()
            S_val, S_der = circle_bounds(c, r, m, N)
            A = coeffs(G_series(c, m, N, K_MAX + 1), K_MAX + 2)
            if derivative:                          # F = G': its coefficients b_k = (k+1) a_(k+1)
                A = [A[i + 1] * (i + 1) for i in range(K_MAX + 1)]
                S = S_der
                eps_v = eps / (r - hh)
                eps_d = 2 * eps / (r - hh) ** 2
            else:
                S = S_val
                eps_v, eps_d = arb(eps), eps / (r - hh)
            box_w = min(Fraction(panel[i][2 * c2 + 1] - panel[i][2 * c2], scale) for i in (0, 1) for c2 in (0, 1))
            K, tail_v, tail_d = taylor_tails(A, hh, qq, S, r, box_w)
            Ks.append(K)
            val = enclose(A[0], A[1], A[2], h, (tail_v + eps_v).upper())
            der = enclose(A[1], 2 * A[2], 3 * A[3], h, (tail_d + eps_d).upper())
            ms = [margin(val[0], panel[0][0], panel[0][1], scale), margin(val[1], panel[0][2], panel[0][3], scale),
                  margin(der[0], panel[1][0], panel[1][1], scale), margin(der[1], panel[1][2], panel[1][3], scale)]
            mm = min(ms)
            worst = min(worst, mm)
            fails += mm < 0
    return {"piece": path.replace("\\", "/").split("/")[-1], "function": "f'" if derivative else "f",
            "m": m, "N": N, "K_max_used": max(Ks), "panels": k, "fail": fails, "worst_margin": round(worst, 6)}


def main():
    rows = []
    circle = "--circle" in sys.argv
    for path in [x for x in sys.argv[1:] if not x.startswith("--")]:
        row = check_piece(path) if circle else check_piece_termwise(path)
        rows.append(row)
        print(json.dumps(row), flush=True)
    print(json.dumps({"pieces": len(rows), "panels": sum(r["panels"] for r in rows),
                      "panels_failing": sum(r["fail"] for r in rows),
                      "worst_margin": min(r.get("worst_margin", r.get("worst_margin_K_plus_2")) for r in rows)}))


if __name__ == "__main__":
    main()
