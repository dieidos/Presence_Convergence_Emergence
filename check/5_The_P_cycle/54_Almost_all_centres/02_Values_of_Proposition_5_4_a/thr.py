import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys
sys.argv=[sys.argv[0], sys.argv[1]]
from mv import *
for T in (H, 10**20):
  for C1,name in ((C1_pre,"Preissmann"),(C1_mv,"MV 3pi/2")):
    lo,hi=0.1,0.15
    for _ in range(14):
        mid=(lo+hi)/2
        r=bound(mid,T,C1,sums(mid))[1]
        if r.upper()>=1: lo=mid
        else: hi=mid
    print(T,name,"ratio<1 certified at S=%.5f (ratio %.4f); ratio>=1 at S=%.5f"%(hi,float(bound(hi,T,C1,sums(hi))[1].upper()),lo),flush=True)
