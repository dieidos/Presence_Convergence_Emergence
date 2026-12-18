# T3b: the T3 count with the np.arange grid and with an exact grid covering each window once.
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '51_Barrier_for_upper_bounds', '01_Theorem_B'))   # common.py, kept once
from common import *
# Diagnostic: np.arange(a, a+40, S/2) covers n*step = ceil(40/step)*step, i.e. 40.25 for S = 0.7.
out={}
for S in (0.5,0.7,1.0):
    for mode in ("arange","exact"):
        if mode=="arange": step=S/2
        else: step=40/round(40/(S/2))
        kappa=S*np.sqrt(np.pi)/step; tot=0; exact=0; cov=0
        for a in range(10,810,40):
            C=np.arange(a,a+40,step) if mode=="arange" else a+step*np.arange(round(40/step))
            cov+=len(C)*step
            tr=sum(sum(weil_pair(x,y,S) for x in (c,-c) for y in (c,-c)) for c in C)
            cnt=tr/(2*kappa); nz=int(np.sum((G>=a)&(G<a+40))); tot+=cnt; exact+=round(cnt)==nz
        out[f"{S}-{mode}"]={"step":step,"covered":float(cov),"total":float(tot),"exact_windows":int(exact)}
        print(S,mode,out[f"{S}-{mode}"])
json.dump(out,open(os.path.join(HERE,"compare_count_grids.json"),"w"),indent=1)
