# T4: the δ² law at four heights (zeros side only). T6: the older "amplification" thresholds, computed with the
# interpolated ψ of common.py; superseded by explicit_formula_threshold.py (ψ evaluated directly), kept as the "old computation" series.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
res={"T4":{},"T6":{}}
def lam_min(W,scale): return np.linalg.eigvalsh(W).min()/scale
# T4: the δ² law at four heights (S = 1)
S=1.0
for t0 in (20.5,55,100.5,300.5):
    C=np.arange(t0-8,t0+8,S/2); Wz=weil_matrix_zeros(C,S); sc=np.abs(np.linalg.eigvalsh(Wz)).max()
    ds=np.array([0.005,0.01,0.02,0.04]); v=np.array([abs(lam_min(Wz+weil_matrix_zeros(C,S,fake(t0,d))-Wz,sc)) for d in ds])
    slope=np.polyfit(np.log(ds),np.log(v),1)[0]
    res["T4"][str(t0)]={"slope":float(slope),"vals":v.tolist()}; print("T4 t0",t0,"slope",round(slope,3))
# T6: amplification at three heights (interpolated ψ; see the header)
for t0 in (30.5,55,100.5):
    row={}
    for k in (1,2,4,8):
        S=2/np.sqrt(k); C=np.arange(t0-5,t0+5.01,S/2)
        Wz=weil_matrix_zeros(C,S); Wp=weil_matrix_primes(C,S); sc=np.abs(np.linalg.eigvalsh(Wz)).max(); noise=np.abs(Wp-Wz).max()/sc
        c=abs(lam_min(Wz+weil_matrix_zeros(C,S,fake(t0,0.01))-Wz,sc))/1e-4
        row[str(k)]={"noise":float(noise),"thr":float(np.sqrt(noise/c))}
    res["T6"][str(t0)]=row; print("T6 t0",t0,{k:round(v["thr"],6) for k,v in row.items()})
json.dump(res,open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "T46.json"),"w"))
