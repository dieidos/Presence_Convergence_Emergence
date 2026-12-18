# T1: duality between the primes side and the zeros side of the explicit formula, on 200 random test functions.
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '51_Barrier_for_upper_bounds', '01_Theorem_B'))   # common.py, kept once
from common import *
rng=np.random.default_rng(7); errs=[]
for _ in range(200):
    c=rng.uniform(0,100); S=rng.uniform(0.6,3)
    prim=weil_pair(c,c,S)+weil_pair(c,-c,S)+weil_pair(-c,c,S)+weil_pair(-c,-c,S)   # h = F_c² (a square)
    zero=float(sum(2*Fv(g,np.array([c]),S)[0]**2 for g in G))
    errs.append(abs(prim-zero)/max(1,abs(zero)))
errs=np.array(errs); json.dump({"n":200,"max":float(errs.max()),"median":float(np.median(errs))},open(os.path.join(HERE,"check_duality.json"),"w"))
print("T1 duality: 200 random test functions; max deviation",errs.max(),"; median",np.median(errs))
