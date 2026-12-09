"""Exact region-by-region duals for the remaining high four-layer band."""
from fractions import Fraction as F
from itertools import combinations
from verify_cap_59_140_ordinary_cells import c, lam, dual, rows, grid

C=10*c
t=[(C,F(-j)) for j in range(4)]+[(F(0),F(1))]
def v(p,b):
    return p[0]+p[1]*b

def forbidden(case,p):
    for k in range(2,10):
        for j in range(1,10):
            if case=="g2" and (k+j*p)%2:
                continue
            if case=="g1":
                lower=(F(10-k,j),F(-k,10*j))
                upper=(F(68,7*j),(F(9,35)-k)/j)
            else:
                lower=(F(10-2*k,j),F(4*k,5*j))
                upper=((14-2*C)/j,(F(22,5)-k)/j)
            yield lower,upper
    if case=="g1":
        yield (F(8,7),F(-1,35)),t[3]
    elif p==0:
        yield t[4],t[3]

def allowed(l,r,H,b):
    l=v(l,b);r=v(r,b)
    avoid=sorted((max(l,v(x,b)),min(r,v(y,b))) for x,y in H
                 if max(l,v(x,b))<min(r,v(y,b)))
    if r<=l:
        return F(0)
    ans=0
    for u,w in avoid:
        ans+=max(0,u-l)
        l=max(l,w)
    return ans+r-l

def caps(case,a,b):
    A=10*a;B=10*b
    H=[list(forbidden(case,p)) for p in range(1 if case=="g1" else 2)]
    for i in range(4):
        for j in range(i+1,5):
            L=sum(allowed(t[j],t[i],x,A) for x in H)/(10*len(H))
            R=sum(allowed(t[j],t[i],x,B) for x in H)/(10*len(H))
            slope=(R-L)/(b-a)
            vec=tuple(int(i<=k<j) for k in range(4))
            yield vec+(-slope,), L-slope*a, (case,i,j)

def cuts(case,l,r):
    allpts=set(t)
    for p in range(1 if case=="g1" else 2):
        for a,b in forbidden(case,p):
            allpts.add(a);allpts.add(b)
    roots={l,r}
    for (a,x),(b,y) in combinations(allpts,2):
        if x!=y:
            u=(b-a)/(x-y)
            if l<u<r:
                roots.add(u)
    for L,a,b in grid():
        if L==4:
            for x in [10*a,10*b]:
                if l<x<r:
                    roots.add(x)
    ss=sorted(roots)
    return [(a/10,b/10) for a,b in zip(ss,ss[1:])]

if __name__=="__main__":
    for case,l,r in (("g1",F(251,252),F(225,217)),("g2",F(251,252),F(155,154))):
        result=[]
        cc=cuts(case,l,r)
        assert cc[0][0]==l/10 and cc[-1][1]==r/10
        assert all(x[1]==y[0] for x,y in zip(cc,cc[1:]))
        for a,b in cc:
            u=dual(4,a,b,rows(4,a,b)+list(caps(case,a,b)))
            assert u<=lam,(case,10*a,10*b,u)
            result.append(u)
        print('PASS',case,len(result),'exact cells; max upper',max(result))
