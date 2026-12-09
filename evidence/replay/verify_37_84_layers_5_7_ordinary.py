"""Exact ordinary part of the cap-37/84 grid for L=5,6,7."""
from fractions import Fraction as F
from math import ceil
from scipy.optimize import linprog
from functools import lru_cache
c=F(37,84)
lam=F(3,28)
@lru_cache(None)
def inds(h,j,low,L):
    if h==0:return [()] if j==0 else []
    if j<low*h or j>(L-1)*h:return []
    return [(i,)+tail for i in range(max(low,j-(h-1)*(L-1)),min(L-1,j//h)+1)
            for tail in inds(h-1,j-i,i,L)]

def th(J,h): return (h*c-1)/(1+J)
def rows(L,l,r):
    rr=[]
    for h in range(2,8):
        j0=max(0,ceil((h*c-1)/l-1))
        for j in range(j0,min(h*(L-1),j0+(8 if L<=6 else 2))+1):
            for I in inds(h,j,0,L):
                p=tuple(I.count(i) for i in range(L))
                rr.append((p+(-1,),0,('tu',I)))
    for i in range(L):
        p=tuple(int(i==j) for j in range(L))
        rr.append((p+(i+1,),c,('cap',i)))
        rr.append((p+(-1,),0,('a',i)))
        if i+1<L: rr.append((tuple(int(j==i+1)-int(j==i) for j in range(L))+(0,),0,('mon',i)))
        for k in range(3,32):
            # endpoint bound on actual cap, valid if both endpoints select the same line.
            t=F(1,k)
            a=[(p+(1,),t,('endpoint-low',i,k)),(p+(i,),c-t,('endpoint-hi',i,k))]
            v=lambda u,x:u[1]-u[0][-1]*x
            if v(a[0],l)>=v(a[1],l) and v(a[0],r)>=v(a[1],r): rr.append(a[0])
            elif v(a[1],l)>=v(a[0],l) and v(a[1],r)>=v(a[0],r): rr.append(a[1])
    return rr
P={5:[(F(23,294),F(9,112)),(F(1,12),F(16,189))],
   6:[(F(1,14),F(37,504))],7:[(F(23,378),F(37,588))]}

def grid():
    for L in range(5,8):
        l=c/(L+1);r=c/L
        cut={l,r}|{x for I in P[L] for x in I if l<x<r}
        for h in range(2,8):
            for j in range(h*(L-1)+1):
                q=th(j,h)
                if l<q<r: cut.add(q)
        for i in range(L):
            if i==1:continue
            for k in range(3,32):
                q=(c-F(2,k))/(i-1)
                if l<q<r: cut.add(q)
        cut=sorted(cut)
        for a,b in zip(cut,cut[1:]):yield L,a,b

def dual(L,l,r,rr):
    rr=rr+[((0,)*L+(1,),r,('right',)),((0,)*L+(-1,),-l,('left',))]
    r0=linprog([-1]*L+[0],[[float(j) for j in a] for a,b,z in rr],
              [float(b) for a,b,z in rr],bounds=[(0,None)]*(L+1),method='highs-ds')
    assert r0.success
    supp=[(F(float(-w)).limit_denominator(10**9),a,F(b)) for w,(a,b,z) in zip(r0.ineqlin.marginals,rr) if w<-1e-11]
    assert all(w>=0 for w,a,b in supp)
    V=[sum(w*a[j] for w,a,b in supp) for j in range(L+1)]
    assert min(V[:-1])>0
    fac=max(F(1),1/min(V[:-1]))
    val=fac*(sum(w*b for w,a,b in supp)+max(-l*V[-1],-r*V[-1]))
    assert val<=lam,(L,l,r,val,r0.fun,V)
    return val

if __name__=='__main__':
    ledger=[]
    full=set(grid())
    for L,a,b in sorted(full):
        if any(u<=a and b<=v for u,v in P[L]):continue
        q=dual(L,a,b,rows(L,a,b))
        ledger.append((L,a,b,q))
    ch=sorted([(a,b) for L,a,b,q in ledger]+[I for boxes in P.values() for I in boxes])
    assert ch[0][0]==c/8 and ch[-1][1]==c/5
    assert all(x[1]==y[0] for x,y in zip(ch,ch[1:]))
    print('PASS:',len(ledger),'exact ordinary grid cells, max upper',max(q for L,a,b,q in ledger))
