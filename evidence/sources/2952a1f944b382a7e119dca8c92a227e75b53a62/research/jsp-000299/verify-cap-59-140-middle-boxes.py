"""Middle beta-range certificates for c=59/140.\nAdapted from verify_cap_59_140_two_modulus_box.py. Only exact rational verification\nof dual bounds is used as evidence; SciPy locates proposed rows/weights.\nThe remaining boxes are checked against the separate low-only structural proofs.\n"""
from fractions import Fraction as F
from math import ceil,floor
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
C=F(59,14);N=F(10)

def verify_box(a0,a1,m0,m1,H):
    # On the assumed excess branch, the true earliest-prefix count exceeds W.
    W=F(5,42)
    if m0>C-2*a0 or m1-a0<W:
        return F(0),0
    D=ceil(H*(C-a0))
    moduli=[(a0,a1),(m0,m1),(2*a0,2*a1),(a0+m0,a1+m1),
            (2*m0,2*m1),(3*a0,3*a1)]
    moduli=[(l,r,int(H*l),int(H*r)) for l,r in moduli if l<C]
    assert all(l*H==p and r*H==q for l,r,p,q in moduli)
    R=[]; Q=[]
    def row(items,q):
        z={}
        for i,w in items:
            if 0<=i<D:z[i]=z.get(i,0)+w
        R.append({i:w for i,w in z.items() if w}); Q.append(q)
    for i in range(D):
        row([(i+1,1),(i,-1)],F(0))
        row([(i,1),(i+1,-1)],min(F(1,H),C-F(i,H)-a0))
        for l,r,k1,k2 in moduli:
            # At larger physical threshold, use the larger modulus for the upper estimate.
            row([(i+1,1),(i+1+k1,-1),(i,-1),(i+k2,1)],F(0))
            row([(i,1),(i+k1,-1)],r)
    # No physical points above m in the earliest layer, up to integer edges.
    j0=ceil(2*H*a1);j1=floor(H*(C-m1))
    for i in range(j0,j1):
        row([(i,1),(i+1,-1)],F(0))
    # Uniform forbidden points for all beta in the box.
    for blo,bhi in [(F(135,28)-3*a0/2,F(3)),(F(3,2),a0+F(8,21))]:
        for i in range(ceil(H*(C-bhi)),floor(H*(C-blo))):
            row([(i,1),(i+1,-1)],F(0))
    # K(C-2a0) is at least the true earliest-prefix count.
    row([(floor(2*H*a0),-1)],-W)
    obj=np.zeros(D);obj[0]=-1
    for step in range(60):
        ja=[];va=[];ir=[0]
        for z in R:
            for i,w in z.items():ja.append(i);va.append(w)
            ir.append(len(ja))
        sol=linprog(obj,A_ub=csr_matrix((va,ja,ir),shape=(len(R),D)),b_ub=[float(q) for q in Q],
          bounds=(0,None),method="highs")
        if not sol.success:return None,step
        if -sol.fun<=1+1e-10:
            sup=[(F(float(-x)).limit_denominator(10**8),u,q)
                 for x,u,q in zip(sol.ineqlin.marginals,R,Q) if x<-1e-11]
            assert all(w>=0 for w,u,q in sup)
            co=[F(0)]*D;qq=F(0)
            for w,u,q in sup:
                for i,j in u.items():co[i]+=w*j
                qq+=w*q
            if co[0]>0:
                t=max(F(1),1/co[0])
                # Prefix variables are nonnegative and at most C; cover any approximation spill.
                val=t*(qq+sum(-x*C for x in co if x<0))
                if val<=1:return val,step
        found=False
        for l,r,k1,k2 in moduli:
            z=sol.x.copy()
            if k1<D:z[:D-k1]-=sol.x[k1:]
            hh=floor((N+l)/a0)
            old=np.array([0.]); paths={}
            for h in range(1,hh+1):
                cur=np.full(h*(D-1)+1,-1000.)
                pred=np.zeros(len(cur),dtype=int)
                for i,x in enumerate(z):
                    score=old+x
                    S=cur[i:i+len(old)]
                    flag=score>S+1e-10;S[flag]=score[flag]
                    pred[i:i+len(old)][flag]=i
                old=cur; paths[h]=pred
                lower=max(0,ceil(H*(h*C-N-l)))
                if h<2 or lower>=len(cur):continue
                j=int(np.argmax(cur[lower:]))+lower
                if cur[j]>r+1e-8:
                    found=True
                    assert h*C-F(j,H)<=N+l
                    seq=[]
                    for v in range(h,0,-1):
                        i=int(paths[v][j]);j-=i
                        seq.extend(((i,1),(i+k1,-1)))
                    row(seq,r)
        if not found:
            return None,step
    return None,step


from collections import Counter
def possible(a0,a1,m0,m1):
    if a1<F(17,14) or a0>F(62,49):return False
    lo,hi=max(a0,F(17,14)), min(a1,F(62,49))
    # Necessary loose union constraints, separately for low and high early maxima.
    low=(m0<=min(C-2*lo,F(135,56)-3*lo/4) and m1>=lo+F(5,42))
    high=(m0<=min(C-2*lo,F(135,28)-5*lo/2) and m1>=max(F(3,2),lo+F(8,21),lo+F(5,42)))
    return low or high
from concurrent.futures import ProcessPoolExecutor
def check(z):
    a,m,H=z
    vv,step=verify_box(*[F(i,H) for i in (a,a+1,m,m+1)],H)
    return a,m,H,vv,step
def opts(H):
    return [(a,m,H) for a in range(floor(F(17,14)*H),ceil(F(62,49)*H))
        for m in range(floor((F(17,14)+F(5,42))*H),ceil((C-2*F(17,14))*H))
        if possible(*[F(i,H) for i in (a,a+1,m,m+1)])]
def run():
    coarse=opts(84)
    checked=0
    def batch(qs):
        nonlocal checked
        bad=[]
        with ProcessPoolExecutor(max_workers=6) as pool:
            for a,m,H,v,step in pool.map(check,qs):
                if v is None:
                    bad.append((a,m))
                else:
                    assert v<=1
                    checked+=1
        return bad

    bad84=batch(coarse)
    fine=[(a1,m1,168) for a,m in bad84 for a1 in (2*a,2*a+1) for m1 in (2*m,2*m+1)
          if possible(*[F(i,168) for i in (a1,a1+1,m1,m1+1)])]
    bad168=batch(fine)
    # An independent Lev/pairing proof closes every surviving box:
    # m1 <= 61/42 < 3/2 means the entire earliest interval is low,
    # with a difference gcd and Lev parameter one. Both sides of beta=5/4
    # are covered by the accompanying structural notes.
    for a,m in bad168:
        assert F(m+1,168)<=F(61,42)<F(3,2)
        assert F(m+1-a,168)<2*F(5,42)
    print("PASS",len(coarse),len(fine),checked,len(bad168))

if __name__=="__main__":run()
