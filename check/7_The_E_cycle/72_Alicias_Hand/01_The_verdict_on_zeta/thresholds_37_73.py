# Thresholds of the request S = 2, centres 14 and 21, coefficients +1 and -1: first step where Q > r_m (the calendar ball no longer contains 0) and first step where Q > 2 r_m (an independent enclosure suffices). Usage: python -I thresholds_37_73.py verify.py
import sys, importlib.util
p = sys.argv[1]
spec = importlib.util.spec_from_file_location("v", p); v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
from flint import arb, ctx
ctx.prec = 160
Q = v.oracle(256, 8, 160)
print("Q =", Q.str(12))
first_r = first_2r = None
for m in range(1, 120):
    r = v.scheduled_radius(m)
    if first_r is None and (Q - r) > 0: first_r = m
    if first_2r is None and (Q - 2*r) > 0: first_2r = m
    if m in (35,36,37,38,71,72,73,74,75): print(m, "r =", r.str(8), " Q-r>0:", (Q-r)>0, " Q-2r>0:", (Q-2*r)>0)
print("first step with Q > r_m (true value of Q):", first_r)
print("first step with Q > 2 r_m (an independent enclosure suffices):", first_2r)
