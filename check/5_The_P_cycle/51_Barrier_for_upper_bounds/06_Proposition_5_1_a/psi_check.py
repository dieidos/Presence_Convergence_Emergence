import mpmath as mp
mp.mp.dps=30
# Lemma: Re psi(1/4+iy) >= log y - 1/y^2 for y>=1 ; and min over all y is at y=0
worst=1e9
for k in range(0,4001):
    y=1+k*0.05
    d=mp.re(mp.digamma(mp.mpf(1)/4+1j*y))-(mp.log(y)-1/y**2)
    worst=min(worst,d)
for y in [10**j for j in range(3,13)]:
    d=mp.re(mp.digamma(mp.mpf(1)/4+1j*y))-(mp.log(y)-1/mp.mpf(y)**2); worst=min(worst,d)
print("min margin of Re psi - (log y - 1/y^2), y>=1:", mp.nstr(worst,6))
vals=[mp.re(mp.digamma(mp.mpf(1)/4+1j*y)) for y in [0,0.1,0.3,0.5,1,2]]
print("Re psi(1/4+iy) at y=0,.1,.3,.5,1,2:",[mp.nstr(v,6) for v in vals])
