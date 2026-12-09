#!/usr/bin/env python3
"""Exact dual replay for the at-most-four-layer box part at cap 37/84.

Usage: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify-cap-37-84-four-layer-boxes.py [all|base72|base144|reflected|sparse144|sparse288].
SciPy proposes tuples and certificate weights. A cell is admitted only by
exact Fraction inequalities; a displayed LP optimum is never a certificate.
"""
from fractions import Fraction as F
from math import ceil, floor
from concurrent.futures import ProcessPoolExecutor
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

C=F(37,9)
N=F(28,3)
A0=F(101,117)
A1=F(1)
def baseline_box(a0,a1,m0,m1,H):
    # On the assumed excess branch, the true earliest-prefix count exceeds W.
    W=max(F(0),1-a1)
    if m0>C-3*a0 or m1-a0<W:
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
    j0=ceil(3*H*a1);j1=floor(H*(C-m1))
    for i in range(j0,j1):
        row([(i,1),(i+1,-1)],F(0))
    # Known low L3/L2 row inequalities imply missing physical windows.
    for blo,bhi in [((C-a0)/3,F(10,9)),((C-a0)/2,F(8,5))]:
        for i in range(ceil(H*(C-bhi)),floor(H*(C-blo))):
            row([(i,1),(i+1,-1)],F(0))
    # K(C-3a0) is at least the true earliest-prefix count.
    row([(floor(3*H*a0),-1)],-W)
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


def enhanced_box(a0,a1,m0,m1,H,sparse=False):
    # On the assumed excess branch, the true earliest-prefix count exceeds W.
    W=max(F(0),1-a1, (3*a0-2)/13 if a0>=F(8,9) else F(0))
    if m0>C-3*a0 or m1-a0<W:
        return F(0),0
    D=ceil(H*(C-a0))
    moduli=[(a0,a1),(m0,m1),(2*a0,2*a1),(a0+m0,a1+m1),
            (2*m0,2*m1),(3*a0,3*a1),(2*a0+m0,2*a1+m1),
            (a0+2*m0,a1+2*m1),(3*m0,3*m1),(4*a0,4*a1)]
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
    j0=ceil(3*H*a1);j1=floor(H*(C-m1))
    for i in range(j0,j1):
        row([(i,1),(i+1,-1)],F(0))
    # Known low L3/L2 row inequalities imply missing physical windows.
    for blo,bhi in [((C-a0)/3,F(10,9)),((C-a0)/2,F(8,5))]:
        for i in range(ceil(H*(C-bhi)),floor(H*(C-blo))):
            row([(i,1),(i+1,-1)],F(0))
    if sparse:
        # All selected cells here are low-only; true Lev gap masks.
        B=2*(m1-a0-W)
        for j in range(3,11):
          for r in range(0,10-j):
           for k0 in range(0,10-j-r):
            for k in range(1,11-j-r-k0):
              lo=(N-r*a0-(j+k0)*m0+B)/k
              hi=(N-(j+r)*a1-k0*m1-B)/k
              if hi<=lo:continue
              for i in range(max(0,ceil(H*(C-hi))),min(D,floor(H*(C-lo)))):
               row([(i,1),(i+1,-1)],F(0))
        # This branch assumes early mass w <= 14/135-1/110.
        row([(ceil(3*H*a1),1)],min(F(14,135)-F(1,110),(N-2*a0-7*m0)/2,4*a1+m1-N/2))
    # K(C-3a0) is at least the true earliest-prefix count.
    row([(floor(3*H*a0),-1)],-W)
    # Real anchors impose further, independent forbidden-target reflections.
    anchors=[(i*a0+j*m0,i*a1+j*m1) for i in range(14) for j in range(11)
               if i+j and i*a1+j*m1<N and N-i*a0-j*m0<=2*C+F(1,2)]
    # For P+a shift and P+P, use elementary one-dimensional sumset growth.
    # Avoid P upper bound if moving earliest threshold could include late points:
    # F(C-ceil(3Ha1)/H) ≤ |P|, while F(C-floor(3Ha0)/H) ≥ |P|.
    pj=ceil(3*H*a1)
    for h in range(2,ceil(C/a0)):
        for i in range(D):
            t=C-F(i,H)
            if t<a1 or i<pj: continue
            tt=t+(h-1)*m1; ll=h*a0
            p=max(0,floor(H*(C-tt))); q=min(D,ceil(H*(C-ll)))
            if tt<=C and p<=q:
                row([(i,1),(pj,h-1),(p,-1),(q,1)],F(0))
    if sparse:
        # Deduplicate rows; repeated masks are equivalent.
        rr={}
        for vec,rhs in zip(R,Q):
            key=tuple(sorted(vec.items()))
            rr[key]=min(rhs,rr.get(key,rhs))
        R=[dict(x) for x in rr];Q=list(rr.values())
    obj=np.zeros(D);obj[0]=-1
    V=np.arange(D+1,dtype=int)
    lookup={}
    for l,r in anchors:
        P=ceil(H*(2*C-N+r));q0=floor(H*(2*C-N+l))
        if q0<=0 or P-D>D:continue
        pp=np.maximum(0,P-V); qq=np.minimum(D,q0-V)
        jj=np.minimum(V-1,q0-pp)
        ok=np.flatnonzero((jj>=0)&(pp<=D))
        if len(ok):lookup[P,q0]=(pp,qq,jj,ok)
    def max_args(z):
        out=[];best=-1e20;ind=0
        for i,x in enumerate(z):
            if x>best:best=x;ind=i
            out.append(ind)
        return np.array(out,dtype=int)
    for step in range(60):
        ja=[];va=[];ir=[0]
        for z in R:
            for i,w in z.items():ja.append(i);va.append(w)
            ir.append(len(ja))
        sol=linprog(obj,A_ub=csr_matrix((va,ja,ir),shape=(len(R),D)),b_ub=[float(q) for q in Q],
          bounds=(0,None),method="highs")
        if not sol.success:
            if sol.status != 2:return None,step
            A=csr_matrix((va,ja,ir),shape=(len(R),D))
            from scipy.sparse import vstack
            f=linprog(np.ones(len(R)),A_ub=vstack([-A.T,csr_matrix([[float(q) for q in Q]])]),
                      b_ub=[0.]*D+[-1.],bounds=(0,None),method='highs')
            if not f.success:return None,step
            co=[F(0)]*D;rhs=F(0)
            for x,u,q in zip(f.x,R,Q):
                if x<=1e-11:continue
                x=F(float(x)).limit_denominator(10**8)
                assert x>=0
                for i,j in u.items():co[i]+=x*j
                rhs+=x*q
            if rhs+sum(-x*C for x in co if x<0)<0:return F(0),step
            return None,step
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
        ss=np.append(sol.x,0.)
        for pp,qq,jj,ok in lookup.values():
            A=ss-ss[np.maximum(qq,0)]+V/H
            inds=max_args(A)[jj[ok]]
            scores=A[inds]-ss[ok]+ss[pp[ok]]-ok/H
            k=int(np.argmax(scores))
            if scores[k]>1e-8:
                i=int(inds[k]);j=int(ok[k]);p=int(pp[j]);q=int(qq[i])
                assert i<j and p<=q
                row([(i,1),(j,-1),(p,1),(q,-1)],F(j-i,H))
                found=True
        for l,r,k1,k2 in moduli:
            jj=V-(k2-k1)
            ok=np.flatnonzero((V>0)&(jj>=0)&(V+k1<=D))
            if len(ok):
                A=ss[np.minimum(D,V+k2)]-ss
                ii=max_args(A)[np.minimum(jj[ok],ok-1)]
                scores=A[ii]+ss[ok]-ss[ok+k1]
                k=int(np.argmax(scores))
                if scores[k]>1e-8:
                    i=int(ii[k]);j=int(ok[k])
                    row([(i+k2,1),(j+k1,-1),(i,-1),(j,1)],F(0))
                    found=True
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



# Recorded subdivision addresses. Addresses excluded here are handled by
# the next finer stage or by the analytic dense branch in the companion note.
R72={(65,74),(65,91),(65,92),(65,93),(65,94),(65,95),(65,96),(65,97),
     (66,72),(66,73),(66,74),(66,75),(66,92),(66,93),
     (67,72),(67,73),(67,74),(67,75),(68,73),(68,74)}
R144={(132,149),(133,148),(133,149),(133,150),(134,147),
      (134,148),(134,149),(135,148),(135,149)}
DENSE={(134,148),(134,149),(135,148),(135,149)}

def children(pairs):
    return {(a,m) for u,v in pairs for a in (2*u,2*u+1) for m in (2*v,2*v+1)}

def coords(a,m,H):
    return [F(i,H) for i in (a,a+1,m,m+1)]

def possible(a0,a1,m0,m1):
    if a1<A0 or a0>A1:
        return False
    beta=max(a0,A0)
    # m>=1 from w>1-beta; adjustable three-layer modulus gap.
    lo=(m1>=1 and m0<=min(C-3*beta,(C-beta)/3))
    hi=(m1>=F(10,9) and m0<=C-3*beta)
    return lo or hi

def selected_possible(pairs,H):
    return {(a,m) for a,m in pairs if possible(*coords(a,m,H))}

def check(spec):
    a,m,H,mode=spec
    p=coords(a,m,H)
    if mode=="baseline":
        value,steps=baseline_box(*p,H)
    else:
        value,steps=enhanced_box(*p,H,sparse=(mode=="sparse"))
    return (a,m),value,steps

def stage(tag,pairs,H,mode,Npairs):
    assert len(pairs)==Npairs,(tag,len(pairs),Npairs)
    with ProcessPoolExecutor(max_workers=6) as pool:
        for (a,m),value,steps in pool.map(check,[(a,m,H,mode) for a,m in sorted(pairs)]):
            assert value is not None and value<=1,(tag,a,m,H,value,steps)
    print("PASS",tag,H,Npairs,flush=True)

def main(part):
    base72={(a,m) for a in range(floor(A0*72),ceil(A1*72))
                    for m in range(72,ceil((C-3*A0)*72))
                    if possible(*coords(a,m,72))}
    base144=selected_possible(children(R72),144)
    assert R72<=base72 and len(base72)==235
    assert R144<=base144 and len(base144)==80
    excluded=(132,149)
    assert F(excluded[0]+1,144)<F(97,105) and F(excluded[1]+1,144)<F(10,9)
    assert DENSE<R144 and excluded not in DENSE
    # Check that the dense branch assumptions on beta, M and gap splitting apply.
    for a,m in DENSE:
        assert F(a,144)>=F(97,105) and F(a+1,144)<=F(17,18)
        assert F(m+1,144)<F(10,9)
    for tag,pairs,H,mode,num in (
        ("base72",base72-R72,72,"baseline",215),
        ("base144",base144-R144,144,"baseline",71),
        ("reflected",R144-DENSE-{excluded},144,"enhanced",4),
        ("sparse144",DENSE-{(135,149)},144,"sparse",3),
        ("sparse288",children({(135,149)}),288,"sparse",4),
    ):
        if part in ("all",tag):
            stage(tag,pairs,H,mode,num)

if __name__=="__main__":
    part=sys.argv[1] if len(sys.argv)>1 else "all"
    assert part in ("all","base72","base144","reflected","sparse144","sparse288")
    main(part)
