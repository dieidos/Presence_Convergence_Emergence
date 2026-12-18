"""Floor of X: how many arches pass alone, W_aa > 0 in balls. python n5_alone.py S X
Prints: S X (arches passing alone) (arches); the lines of log_n5_d.txt are this output at X = 10^8."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys
from b_lib import *
S=float(sys.argv[1]); X=int(float(sys.argv[2]))
B=Ball(S,X); M=gram_mids(800).tolist(); Sa=arb(S); n=0
for a in M:
    A2=(-(2*arb(a))**2/(4*Sa*Sa)).exp()
    v=2*B.k(a,a)+arb(0,math.nextafter(float((2*A2*kabs_bound(arb(0),S)).upper()),math.inf))
    n+=bool(v>0)
print(S,X,n,len(M),flush=True)
