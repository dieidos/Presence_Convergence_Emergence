# Domination of the off-line quadruplet: its contribution to Q equals -16 M_S and outweighs the real zeros as S -> 0.
import os
import mpmath as mp, numpy as np, json
HERE=os.path.dirname(os.path.abspath(__file__))
mp.mp.dps=60
G=np.load(os.path.join(HERE,'..','..','..','data','gammas.npy'))
res=[]
for (g0,delta) in [(52.0,0.1),(52.0,0.02),(300.0,0.1)]:
    zs=[mp.mpf(x) for x in G]+[mp.mpf(-x) for x in G]
    fake=[mp.mpc(g0,-delta),mp.mpc(g0,delta),mp.mpc(-g0,-delta),mp.mpc(-g0,delta)]
    for S in [0.3,0.2,0.15,0.1,0.07,0.05]:
        S=mp.mpf(S); eta=mp.pi*S**2/(2*delta)
        g=lambda z: mp.exp(-z**2/(2*S**2))
        F=lambda c,z: g(z-c)+g(z+c)
        D=lambda z: F(g0+eta,z)-F(g0-eta,z)
        M=mp.exp((delta**2-eta**2)/S**2)
        qf=sum(mp.re(D(z)**2) for z in fake)
        qr=sum(mp.re(D(z)**2) for z in zs)
        res.append(dict(g0=g0,delta=delta,S=float(S),ratio_fake=float(qf/(-16*M)),Q=float(qf+qr),Qsign=int(mp.sign(qf+qr)),rel_rest=float(qr/abs(qf))))
        print(res[-1])
json.dump(res,open(os.path.join(HERE,'domination.json'),'w'),indent=1)
