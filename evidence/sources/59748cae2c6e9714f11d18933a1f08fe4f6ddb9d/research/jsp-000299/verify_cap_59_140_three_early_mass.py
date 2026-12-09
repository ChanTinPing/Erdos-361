"""Exact common-phase certificate for the bottom of the three-layer gap."""
from itertools import combinations
from fractions import Fraction as F
from math import ceil
import numpy as np
from scipy.optimize import linprog

N=F(10); C=F(59,14); M=16; W=(F(1),-F(7,6))
def v(p,b):return p[0]+p[1]*b
def scale(p,k):return p[0]*k,p[1]*k
def add(p,q):return p[0]+q[0],p[1]+q[1]
def sub(p,q):return add(p,scale(q,-1))
def shifts(j):return C,-F(j,M)
def corners(L,l,r):
    ans={l,r}
    for (a,x),(b,y) in combinations(set(L),2):
        if x!=y:
            z=(b-a)/(x-y)
            if l<z<r:ans.add(z)
    z=sorted(ans)
    return list(zip(z,z[1:]))
def len_free(H,l,r,b):
    l=v(l,b);r=v(r,b)
    if r<=l:return F(0)
    U=sorted((max(l,v(x,b)),min(r,v(y,b))) for x,y in H
             if max(l,v(x,b))<min(r,v(y,b)))
    val=F(0)
    for u,w in U:
        if u>l:val+=u-l
        l=max(l,w)
    return val+r-l

def profile_rows(a,b,D,H):
    zero=(0,)*(D+1)
    def row(els,beta=F(0)):
        z=list(zero);z[-1]=beta
        for i,w in els:
            if 0<=i<D:z[i]+=w
        return tuple(z)
    out=[(row([],1),b),(row([],-1),-a)]
    for i in range(D):
        if i+1<D:out.append((row([(i+1,1),(i,-1)]),F(0)))
        out.append((row([(i,1)],-1),F(0)))
        out.append((row([(i,1)],1+F(i,M)),C))
        L=shifts(i+1) if i+1<D else (F(0),F(1))
        U=shifts(i)
        la,lb=len_free(H,L,U,a),len_free(H,L,U,b)
        rate=(lb-la)/(b-a)
        seq=[z for p in range(i,D,M) for z in [(p,1),(p+1,-1)]]
        out.append((row(seq,-rate),la-rate*a))
    ss=ceil(M*C/a)
    for i in range(D):
        for j in range(i,D):
            if i+j>=ss:out.append((row([(i,1),(j,1),(i+j-ss,-1)]),F(0)))
    return out

def certify(rows,a,b,D):
    # Every proposed cut is source-valid throughout [a,b].
    Z=[int(i%M==0) for i in range(D)] + [0]
    hh=13; maxj=hh*(D-1)
    for it in range(150):
        sol=linprog([-z for z in Z],[[float(z) for z in v] for v,_ in rows],
                    [float(q) for _,q in rows],bounds=(0,None),method="highs")
        assert sol.success,(a,b,sol.message)
        if -sol.fun<=1+1e-9:
            break
        x=sol.x[:D]; bb=sol.x[-1]
        dp=np.full((hh+1,maxj+1),-1000.)
        pred=np.zeros((hh+1,maxj+1),dtype=int);dp[0,0]=0.
        before=len(rows)
        for h in range(1,hh+1):
            for i in range(D):
                u=dp[h-1,:maxj+1-i]+x[i]
                flag=u>dp[h,i:]+1e-10
                dp[h,i:][flag]=u[flag];pred[h,i:][flag]=i
            ij=max(0,ceil(M*(h*C-N-a)/a))
            if h<2 or ij>maxj:continue
            j=int(np.argmax(dp[h,ij:]))+ij
            if dp[h,j]>bb+1e-9:
                vec=[0]*D
                for k in range(h,0,-1):
                    i=pred[k,j]
                    vec[i]+=1
                    j-=i
                u=h*C-a*sum(F(i,M)*vec[i] for i in range(D))
                assert u<=N+a, (u,N+a)
                rows.append((tuple(vec)+(-1,),F(0)))
        assert len(rows)>before,(a,b,sol.fun)
    else:
        raise AssertionError((a,b,"separation timeout"))
    sup=[(F(float(-x)).limit_denominator(10**9),u,q)
         for x,(u,q) in zip(sol.ineqlin.marginals,rows) if x<-1e-11]
    assert all(t>=0 for t,u,q in sup)
    V=[sum(t*u[i] for t,u,q in sup) for i in range(D+1)]
    mn=min(V[i] for i in range(D) if Z[i])
    assert mn>0
    t=max(F(1),1/mn)
    # For any small negative unused-coordinate contribution, 0 <= z_i <= b.
    penalty=sum(-V[i]*b for i in range(D) if V[i]<0)
    val=t*(sum(x*q for x,u,q in sup)+max(-V[-1]*a,-V[-1]*b)+penalty)
    assert val<=1,(a,b,val)
    return val

def certify_w(rows,a,b,D):
    # Every proposed cut is source-valid throughout [a,b].
    Z=[-int(i==2*M) for i in range(D)] + [0]
    rows=[(tuple(-int(i%M==0) for i in range(D))+(0,),-1)]+rows
    hh=13; maxj=hh*(D-1)
    for it in range(150):
        sol=linprog([-z for z in Z],[[float(z) for z in v] for v,_ in rows],
                    [float(q) for _,q in rows],bounds=(0,None),method="highs")
        if not sol.success:return None
        if -sol.fun<=-2/15+1e-9:
            break
        x=sol.x[:D]; bb=sol.x[-1]
        dp=np.full((hh+1,maxj+1),-1000.)
        pred=np.zeros((hh+1,maxj+1),dtype=int);dp[0,0]=0.
        before=len(rows)
        for h in range(1,hh+1):
            for i in range(D):
                u=dp[h-1,:maxj+1-i]+x[i]
                flag=u>dp[h,i:]+1e-10
                dp[h,i:][flag]=u[flag];pred[h,i:][flag]=i
            ij=max(0,ceil(M*(h*C-N-a)/a))
            if h<2 or ij>maxj:continue
            j=int(np.argmax(dp[h,ij:]))+ij
            if dp[h,j]>bb+1e-9:
                vec=[0]*D
                for k in range(h,0,-1):
                    i=pred[k,j]
                    vec[i]+=1
                    j-=i
                u=h*C-a*sum(F(i,M)*vec[i] for i in range(D))
                assert u<=N+a, (u,N+a)
                rows.append((tuple(vec)+(-1,),F(0)))
        if len(rows)==before:return None
    else:
        raise AssertionError((a,b,"separation timeout"))
    sup=[(F(float(-x)).limit_denominator(10**9),u,q)
         for x,(u,q) in zip(sol.ineqlin.marginals,rows) if x<-1e-11]
    assert all(t>=0 for t,u,q in sup)
    V=[sum(t*u[i] for t,u,q in sup) for i in range(D+1)]
    penalty=sum(max(0,Z[i]-V[i])*b for i in range(D))
    val=sum(x*q for x,u,q in sup)+max(-V[-1]*a,-V[-1]*b)+penalty
    if val>-F(2,15):return None
    return val

def plain(l,r):
    allpts=[shifts(i) for i in range(55)]+[(F(0),F(1))]
    cc=corners(allpts,l,r)
    # Constrain the maximum with rows valid from each left endpoint.
    # Insert every admissible tuple/monotone order transition.
    cut={v for ss in cc for v in ss}
    for h in range(2,11):
        for i in range(h*55+1):
            b=(h*C-N)/(1+F(i,M))
            if l<b<r:cut.add(b)
    for i in range(1,80):
        b=M*C/i
        if l<b<r:cut.add(b)
    s=sorted(cut)
    result=[]; impossible=[]
    for a,b in zip(s,s[1:]):
        D=ceil(M*(C/((a+b)/2)-1))
        v=certify_w(profile_rows(a,b,D,[]),a,b,D)
        if v is None:
            try:impossible.append((a,b,certify(profile_rows(a,b,D,[]),a,b,D)))
            except AssertionError as e: print('FAIL',a,b,e,flush=True);raise
        else:result.append(v)
    assert s[0]==l and s[-1]==r
    print('PASS',len(result),'exact early mass cells;',len(impossible),'impossible excess cells; max scaled neg-early',max(result))

plain(F(7,6),F(17,14))
