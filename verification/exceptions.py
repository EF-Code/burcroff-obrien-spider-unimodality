"""All b exceptions to LR lower order, a=3 or 4,c=0."""
import json
import sympy as S
from math import comb
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out
t,u=S.symbols('t u')
out=[]
for a in (3,4):
    f=[comb(a,i)+(i==1) for i in range(a+1)]
    g=mul([comb(a-1,i)+(i==1) for i in range(a)], [1,2])
    for r in range(3):
        b=3*t+r; k0=2*t+(2*(r+1))//3
        def ratio(j):
            z=S.Integer(1)
            if j>=0:
                for h in range(1,j+1):z*=2*(b-k0-h+1)/(k0+h)
            else:
                for h in range(0,-j):z*=(k0-h)/(2*(b-k0+h+1))
            return z
        signs=[]
        for p in (f,g):
            ds=[]
            for j in range(-1,a+1):
                z=S.factor(sum(p[i]*(ratio(j+1-i)-ratio(j-i)) for i in range(len(p))))
                num,den=S.fraction(z)
                pn=S.Poly(num.subs(t,u+10),u);pd=S.Poly(den.subs(t,u+10),u)
                def sgn(poly):
                    c=poly.all_coeffs()
                    if all(x>=0 for x in c) and c[-1]>0:return 1
                    if all(x<=0 for x in c) and c[-1]<0:return -1
                    if poly.is_zero:return 0
                    raise AssertionError((a,r,p,j,str(poly)))
                dsign=sgn(pn)*sgn(pd)
                ds.append([j,dsign,str(z)])
            signs.append(ds)
        modes=[next(j for j,s,_ in ds if s<=0) for ds in signs]
        assert 0<=modes[1]-modes[0]<=1,(a,r,modes)
        for i in range(30+r): # all actual b<30 checked below
            b0=i
            p=[comb(b0,k)*2**k for k in range(b0+1)]
            def con(q):
                v=[0]*(len(q)+len(p)-1)
                for k,x in enumerate(p):
                    for j,y in enumerate(q):v[k+j]+=x*y
                return v.index(max(v))
            assert 0<=con(g)-con(f)<=1
        out.append(dict(a=a,bmod3=r,mode_offsets=modes,signs=signs))
print(json.dumps(out,indent=1))
