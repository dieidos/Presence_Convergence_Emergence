# T2: each zero placed from the previous one (gamma_3 to gamma_500), by the minimum of the primes sum near the predicted height.
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '51_Barrier_for_upper_bounds', '01_Theorem_B'))   # common.py, kept once
from common import *
q,lp=primepowers(2_000_000); L=np.log(q); w=lp*q**(-0.65)*(1-L/np.log(2e6))
U=np.array([float(mp.siegeltheta(g))/np.pi for g in G]); n=np.arange(1,len(G)+1); off=np.mean(U-n)
inv=lambda tg,gs: float(mp.findroot(lambda t: mp.siegeltheta(t)-tg*mp.pi,gs))
pred=[];t0=time.time()
for i in range(1,len(G)-1):
    gp=inv(U[i]+1-1.1*(U[i]-(i+1+off)),G[i]+1); h=0.6*2*np.pi/np.log(gp/(2*np.pi))
    tt=np.linspace(gp-h,gp+h,200); f=np.cos(np.outer(tt,L))@w
    j=np.argmin(f); 
    if 0<j<len(tt)-1:                                   # parabolic refinement of the dip
        y0,y1,y2=f[j-1],f[j],f[j+1]; dt=tt[1]-tt[0]; j_=tt[j]+0.5*dt*(y0-y2)/(y0-2*y1+y2)
    else: j_=tt[j]
    pred.append(j_)
pred=np.array(pred); T=G[2:]; e=np.abs(pred-T)
res={"n":int(len(e)),"mean":float(e.mean()),"max":float(e.max()),"frac005":float(np.mean(e<0.05)),"frac01":float(np.mean(e<0.1)),
     "by_block":[float(e[a:a+100].mean()) for a in range(0,len(e),100)],"secs":time.time()-t0}
json.dump(res,open(os.path.join(HERE,"place_zeros_from_primes.json"),"w")); np.save(os.path.join(HERE,"place_zeros_from_primes_err.npy"),e); print(res)
