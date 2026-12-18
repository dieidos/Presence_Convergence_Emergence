# R7 certified in balls (arb). At x1 = T, bottom of each range, the counting argument gives at best
#   N(x1+g) - N(x1-g) >= L := (theta(b) - theta(a))/pi - E(a) - E(b),  a = T - g, b = T + g   (TrudgianS)
# and, by rsTheta_slope (ThetaSlope.lean, proved), theta(b) - theta(a) <= pi*D(b)*(b - a), D(b) = (1/2 log(1/16 + b^2/4) + 1/b - log pi)/(2 pi).
# Hence L <= U := 2g*D(b) - E(a) - E(b). If U <= 2, counting allows 2 zeros in the window: it does not exclude the configuration.
from flint import arb, ctx
ctx.prec=200
pi=arb.pi()
H=arb('3000175332800')
E=lambda T: arb('0.112')*T.log()+arb('0.278')*T.log().log()+arb('2.51')
D=lambda b: ((arb(1)/16+b*b/4).log()/2+1/b-pi.log())/(2*pi)
rows=[('[H, H+10], a=0',H,'0.8673381'),('[H, H+10], a=0.49',H,'0.4470190'),('x1>=H, a<=0.3',H,'1.2954810'),
      ('x1>=H, a=0.4',H,'1.2921175'),('x1>=H, a=0.49',H,'1.1895916'),('x1>=1e15',arb(10)**15,'1.1801860'),
      ('x1>=1e20',arb(10)**20,'1.0346313'),('x1>=1e30',arb(10)**30,'0.8825168'),('x1>=1e50',arb(10)**50,'0.7522022'),
      ('at Phi: x1>=H',H,'1.4195014'),('at Phi: window',H,'1.0210812'),('at Phi: 1e50',arb(10)**50,'0.9302275')]
ok=True
for name,T,gs in rows:
    g=arb(gs); a=T-g; b=T+g
    U=2*g*D(b)-E(a)-E(b)
    cert = (U<2)
    ok &= bool(cert)
    print(f"{name:22s} g={gs}  U in [{U.lower().str(8,radius=False)}, {U.upper().str(8,radius=False)}]  U <= 2 : {'certified' if cert else 'NO'}")
print("all rows certified :",ok)
