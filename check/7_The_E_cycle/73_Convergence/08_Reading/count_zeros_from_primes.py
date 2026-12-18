# T3: counting zeros from the primes side, by windows of length 40 between heights 10 and 810.
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '51_Barrier_for_upper_bounds', '01_Theorem_B'))   # common.py, kept once
from common import *
out={}
for S in (0.5,0.7,1.0):
    step=S/2; kappa=S*np.sqrt(np.pi)/step; tot=0; exact=0; wins=0
    for a in range(10,810,40):
        C=np.arange(a,a+40,step)
        tr=sum(sum(weil_pair(x,y,S) for x in (c,-c) for y in (c,-c)) for c in C)
        cnt=tr/(2*kappa); nz=int(np.sum((G>=a)&(G<a+40))); tot+=cnt; exact+=round(cnt)==nz; wins+=1
    out[str(S)]={"total":float(tot),"zeros":int(np.sum((G>=10)&(G<810))),"exact_windows":int(exact),"windows":wins}
    print(S,out[str(S)])
json.dump(out,open(os.path.join(HERE,"count_zeros_from_primes.json"),"w"))
