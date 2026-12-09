"""JSP-000299 c=59/140: exact duals for proved ordinary cells only."""
from fractions import Fraction as F
from math import ceil
from scipy.optimize import linprog
from functools import lru_cache
c=F(59,140)
lam=F(1,10)
@lru_cache(None)
def inds(h,j,low,L):
    if h==0:return [()] if j==0 else []
    if j<low*h or j>(L-1)*h:return []
    return [(i,)+tail for i in range(max(low,j-(h-1)*(L-1)),min(L-1,j//h)+1)
            for tail in inds(h-1,j-i,i,L)]

def th(J,h): return (h*c-1)/(1+J)
def rows(L,l,r):
    rr=[]
    for h in range(2,9):
        j0=max(0,ceil((h*c-1)/l-1))
        for j in range(j0,min(h*(L-1),j0+(8 if L<=6 else 2))+1):
            for I in inds(h,j,0,L):
                p=tuple(I.count(i) for i in range(L))
                rr.append((p+(-1,),0,('tu',I)))
    for i in range(L):
        p=tuple(int(i==j) for j in range(L))
        tail=tuple(int(i<=j) for j in range(L))
        rr.append((tail+(i+1,),c,('cap',i)))
        rr.append((p+(-1,),0,('a',i)))
        if i+1<L: rr.append((tuple(int(j==i+1)-int(j==i) for j in range(L))+(0,),0,('mon',i)))
        for k in range(3,32):
            # endpoint bound on actual cap, valid if both endpoints select the same line.
            t=F(1,k)
            a=[(tail+(1,),t,('endpoint-low',i,k)),(tail+(i,),c-t,('endpoint-hi',i,k))]
            v=lambda u,x:u[1]-u[0][-1]*x
            if v(a[0],l)>=v(a[1],l) and v(a[0],r)>=v(a[1],r): rr.append(a[0])
            elif v(a[1],l)>=v(a[0],l) and v(a[1],r)>=v(a[0],r): rr.append(a[1])
    return rr
def grid():
    for L in range(3,15):
        l=c/(L+1);r=c/L
        cut={l,r}
        for h in range(2,9):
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
    return val


# The intervals below are in the scaled coordinate beta = 10*alpha.
EXCEPTIONS = {
    3: [(F(31,28), F(37,28))],
    4: [(F(107,112), F(48,49)), (F(251,252), F(59,56))],
    5: [(F(123,154), F(59,70))],
}
if __name__ == "__main__":
    ledger=[]; gaps=[]
    for L,a,b in grid():
        exception=any(10*a>=u and 10*b<=v for u,v in EXCEPTIONS.get(L,[]))
        if exception:
            gaps.append((L,a,b))
        else:
            v=dual(L,a,b,rows(L,a,b))
            assert v<=lam,(L,a,b,v)
            ledger.append((L,a,b,v))
    ch=sorted([(a,b) for _,a,b,_ in ledger]+[(a,b) for _,a,b in gaps])
    assert ch[0][0]==c/15 and ch[-1][1]==c/3
    assert all(x[1]==y[0] for x,y in zip(ch,ch[1:]))
    for L,U in EXCEPTIONS.items():
        for u,v in U:
            cells=sorted((a,b) for l,a,b in gaps if l==L and 10*a>=u and 10*b<=v)
            assert cells and 10*cells[0][0]==u and 10*cells[-1][1]==v
            assert all(x[1]==y[0] for x,y in zip(cells,cells[1:]))
    print("PASS",len(ledger),"exact cells", len(gaps),"unproved cells",
          "max verified upper",max(v for _,_,_,v in ledger),flush=True)
  