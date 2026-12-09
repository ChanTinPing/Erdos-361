"""Exact cap-37/84 check for the final three-layer kappa=3 boxes."""
from fractions import Fraction as F
from math import ceil,floor
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
C=F(37,9);N=F(28,3)
AB=(F(10,9),F(32,27)); MB=(F(8,5),F(17,9))

def verify_box(a0,a1,m0,m1,H):
    # On the assumed excess branch, the true earliest-prefix count exceeds W.
    W=F(4,3)-a1
    D0=(N-3*a0)/2
    if m0>min(C-2*a0,D0-a0) or m1<max(4-2*a1,(N+16-13*a1)/6):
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
    # Physical exclusions common to the entire parameter box.
    bad=[(F(3,2),F(8,5))]
    for U,V in [(D0,F(3)),(F(3,2),F(8,5))]:
      for i in range(1,5):
       for j in range(4):
        for k in range(4):
         x=(U-j*a0-k*m0)/i
         y=(V-j*a1-k*m1)/i
         if x<y and x<C and y>a0:bad.append((max(x,a0),min(y,C)))
    bad.sort()
    forbidden=[]
    for x,y in bad:
      if forbidden and x<=forbidden[-1][1]:
        a,b=forbidden.pop();forbidden.append((a,max(b,y)))
      else:forbidden.append((x,y))
    def capacity(i):
      x=max(a0,C-F(i+1,H));y=C-F(i,H)
      return max(F(0),y-x-sum(max(F(0),min(y,b)-max(x,a)) for a,b in forbidden))
    for i in range(D):
        row([(i+1,1),(i,-1)],F(0))
        row([(i,1),(i+1,-1)],capacity(i))
        for l,r,k1,k2 in moduli:
            # At larger physical threshold, use the larger modulus for the upper estimate.
            row([(i+1,1),(i+1+k1,-1),(i,-1),(i+k2,1)],F(0))
            row([(i,1),(i+k1,-1)],r)
    # No physical points above m in the earliest layer, up to integer edges.
    j0=ceil(2*H*a1);j1=floor(H*(C-m1))
    for i in range(j0,j1):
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



if __name__=="__main__":
 H=84
 values=[];bad=[];pruned=0;total=0
 for a in range(floor(H*AB[0]),ceil(H*AB[1])):
   for m in range(floor(H*MB[0]),ceil(H*MB[1])):
      b=(F(a,H),F(a+1,H),F(m,H),F(m+1,H))
      z,t=verify_box(*b,H)
      total+=1
      if z is None:bad.append((a,m))
      elif z==0 and t==0:pruned+=1
      else:values.append(z)
   print('through beta index',a,'of',ceil(H*AB[1])-1,'verified',len(values),'pruned',pruned,flush=True)
 assert not bad,bad
 assert total==175==pruned+len(values)
 print('PASS:',total,'boxes;',pruned,'geometric exclusions;',len(values),'rational upper certificates; max',max(values),flush=True)
