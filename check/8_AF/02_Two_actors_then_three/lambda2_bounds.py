"""Ball arithmetic (Arb, python-flint) for the order-2 bound Lambda_2 <= S: the prime sums B_j(S).

Imported by lambda2_derived.py, which writes the certificate lambda2_derived.json.

    B_j(S) = sum_n Lambda(n) n^{-1/2} (log n)^j exp(-S^2 (log n)^2 / 4).

Head: n <= X0 in balls. Tail n > X0: for f decreasing on [X0, oo),
    sum_{n > X0} Lambda(n) f(n) <= theta * (X0 f(X0) + int_{X0}^oo f),
theta = log 4 * (1 + log2(X0)/sqrt(X0))  (Erdos, as in theorem W),
and  int_{X0}^oo f = int_{log X0}^oo u^j exp(u/2 - S^2 u^2/4) du <= u0^j e^{g(u0)} / (-g'(u0) - j/u0),
g(u) = u/2 - S^2 u^2/4  (bound by an exponential, valid because the exponent u -> j log u + g(u)
is concave with negative slope at u0).
"""
from flint import arb, ctx

ctx.prec = 100
X0 = 10**6
H = 3000175332800
KAPPA = 6
EPS = arb("1e-10")


def prime_powers(N):
    sieve = bytearray([1]) * (N + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytearray(len(sieve[p * p :: p]))
    out = []
    for p in range(2, N + 1):
        if sieve[p]:
            q = p
            while q <= N:
                out.append((q, p))
                q *= p
    return out


PP = prime_powers(X0)
LOGS = [(arb(q).log(), arb(p).log(), arb(q).sqrt()) for q, p in PP]


def B(S, j):
    S = arb(S)
    head = arb(0)
    for lq, lp, sq in LOGS:
        head += lp / sq * lq**j * (-(S * lq) ** 2 / 4).exp()
    u0 = arb(X0).log()
    g = u0 / 2 - S**2 * u0**2 / 4
    slope = S**2 * u0 / 2 - arb(1) / 2 - arb(j) / u0  # = -(g'(u0) + j/u0), must be > 0
    assert slope > 0
    theta = arb(4).log() * (1 + arb(X0).log() / arb(2).log() / arb(X0).sqrt())
    # X0 f(X0) = sqrt(X0) u0^j exp(-S^2 u0^2/4) = u0^j e^{g(u0)}
    tail = theta * (u0**j * g.exp() + u0**j * g.exp() / slope)
    return head + tail
