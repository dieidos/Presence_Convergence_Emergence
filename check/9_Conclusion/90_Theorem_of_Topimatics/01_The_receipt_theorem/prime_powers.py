"""Count the prime powers p^k <= N (k >= 1) for N = 200 000 and N = 10^9.

These are the sums sum_k pi(N^(1/k)) used by the explicit formula on the primes side: 18 120 prime powers up to
200 000 (input of every contour piece) and 50 851 223 up to 10^9 (S_N with N = 10^9). A segmented sieve of
Eratosthenes counts the primes; the higher powers are counted from the primes up to sqrt(N).
Writes prime_powers.json next to this script.
"""
import json, math, os
import numpy as np


def small_primes(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def prime_count(n, segment=10_000_000):
    """pi(n) by a segmented sieve."""
    base = small_primes(math.isqrt(n))
    count = 0
    for lo in range(0, n + 1, segment):
        hi = min(lo + segment, n + 1)
        seg = np.ones(hi - lo, dtype=bool)
        if lo == 0:
            seg[:min(2, hi)] = False
        for p in base:
            start = max(p * p, ((lo + p - 1) // p) * p)
            if start >= hi:
                if p * p >= hi:
                    break
                continue
            seg[start - lo::p] = False
        count += int(seg.sum())
    return count


def prime_power_count(n):
    """Number of p^k <= n with p prime and k >= 1."""
    total = prime_count(n)
    for p in small_primes(math.isqrt(n)):
        q = int(p) * int(p)
        while q <= n:
            total += 1; q *= int(p)
    return total


if __name__ == '__main__':
    out = {}
    for n in (200_000, 10 ** 9):
        out[str(n)] = prime_power_count(n)
        print(f'prime powers <= {n}: {out[str(n)]}', flush=True)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prime_powers.json'), 'w') as f:
        json.dump(out, f, indent=1)
