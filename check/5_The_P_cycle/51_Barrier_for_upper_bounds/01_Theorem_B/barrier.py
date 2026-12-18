# Barrier: periodisation of a band-limited h at spacing a, compared with its mean, below and above the Nyquist limit.
import os
import mpmath as mp, json
HERE=os.path.dirname(os.path.abspath(__file__))
mp.mp.dps=25
# h band-limited to [-Om,Om]: sinc^4(Om z/4), spectrum = 4-fold convolution of boxes of half-width Om/4
def h(z,Om):
    u=Om*z/4
    return (mp.sin(u)/u)**4 if u!=0 else mp.mpf(1)
def cov(z,a,Om):
    return mp.nsum(lambda n: h(z-n*a,Om),[-mp.inf,mp.inf])
res=[]
a=1.0
zs=[mp.mpc(0.3,0),mp.mpc(0.3,0.25),mp.mpc(0.3,0.45),mp.mpc(0.71,-0.4)]
for Om in [3.0,5.0,6.0,6.5,7.0,9.0]:
    pred=mp.quad(lambda x:h(x,Om),[-mp.inf,0,mp.inf])/a
    vals=[cov(z,a,Om) for z in zs]
    dev=max(abs(v-pred) for v in vals)/abs(pred)
    res.append({"Omega":Om,"a_Omega":Om*a,"sub_Nyquist":bool(Om*a<2*mp.pi),"max_rel_dev":float(dev)})
    print(Om, Om*a<2*float(mp.pi), float(dev))
json.dump(res,open(os.path.join(HERE,'barrier.json'),'w'),indent=1)
