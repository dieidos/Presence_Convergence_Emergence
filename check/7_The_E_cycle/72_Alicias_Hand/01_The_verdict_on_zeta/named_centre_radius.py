"""The radius of the 26i ball at step 73 of the calendar, before and after naming the centre 1000 with coefficient zero.

    python named_centre_radius.py

The request of width 2 names the centres 14 and 21 (coefficients +1 and -1). The radius of the scheduled ball
(scheduled_radius of verify.py) grows with the sum of the absolute values of the distinct named centres:
|14| + |21| = 35, then 35 + 1000 = 1035 once the centre 1000 is named with coefficient zero. The smoothed density Q
does not change (verdict_sums.md); the radius at step 73 goes from about 0.99607 to about 16.95761.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I

from flint import ctx

from verify import scheduled_radius

ctx.prec = 160
for centres, bound in (("14, 21", 35), ("14, 21, 1000", 1035)):
    print(f"centres {centres}: sum of |centres| = {bound}, r_73 = {scheduled_radius(73, bound).str(10)}")
