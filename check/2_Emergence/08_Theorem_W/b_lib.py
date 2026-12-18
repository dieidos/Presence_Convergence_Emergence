"""Prime powers up to X, for the head of B(S) in n4_sn.py and n4_sn_mu100.py."""
import os, sys, math
sys.dont_write_bytecode = True
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np


def prime_powers(X):
    """All prime powers n = p^k <= X, with their prime p: (n, p)."""
    r = np.ones(X + 1, bool); r[:2] = False
    for i in range(2, math.isqrt(X) + 1):
        if r[i]: r[i * i::i] = False
    P = np.flatnonzero(r)
    ns = [P]; ps = [P]
    for p in P[P <= math.isqrt(X)].tolist():
        v = p * p; L = []
        while v <= X:
            L.append(v); v *= p
        if L:
            ns.append(np.array(L)); ps.append(np.full(len(L), p))
    return np.concatenate(ns), np.concatenate(ps)
