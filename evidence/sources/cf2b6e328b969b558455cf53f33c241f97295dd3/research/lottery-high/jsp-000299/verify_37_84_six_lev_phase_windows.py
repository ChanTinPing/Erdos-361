import numpy as np
from math import ceil
from fractions import Fraction as F
from scipy.optimize import linprog
from sys import argv
N=F(28,3); C=F(37,9)

def affine(l,r,L,Q,goal,mode):
  # coordinate i means t_i = C-i*beta/Q; cap layers are indices divisible by Q.
  m=min(int(Q*(C/r-1))+1,Q*(L-1)+1+Q//2) # extra sublayers if their thresholds stay >= beta
  m=max(m,Q*(L-1)+1)
  V=np.eye(m,dtype=int)
  rows={}
  def add(vec,bcoef,b=0):
    x=tuple(map(int,vec))+(F(bcoef),)
    if x not in rows or b<rows[x]:rows[x]=F(b)
  for i in range(m):
    add(V[i],-1);add(V[i],F(i,Q)+1,C)
    for k in range(3,15):
      for j in range(12):
        t0=N/k;tc=F(j,k)
        # upper max (t0-(tc+1)*beta, C-t0+(tc-i/Q)*beta).
        b1,b2=t0,C-t0;c1,c2=-tc-1,tc-F(i,Q)
        d0=b1-b2;d1=c1-c2
        if d0+d1*l>=0 and d0+d1*r>=0:add(V[i],-c1,b1)
        elif d0+d1*l<=0 and d0+d1*r<=0:add(V[i],-c2,b2)
    if i:
      add(V[i]-V[i-1],0)
      add(V[i-1]-V[i],-F(1,Q))
  g=1 if mode=='step1' else 2
  W=lambda b:1-F(10,7)*b
  j0=13 if g==1 else 12
  Lbounds=[lambda b:C-6*b,lambda b:(N-j0*b-2*g*W(b))/(j0-2)]
  # A constant forbidden subset common to the entire beta cell, for each parity separately.
  forbidden=[[],[]]
  for h in range(2,14):
    for k in range(1,15):
      z=max((N-h*(b+g*W(b)))/k for b in (l,r))
      y=max(min((N-h*b-2*f(b)+2*g*W(b))/k for b in (l,r)) for f in Lbounds)
      if z>=y or z>C or y<l:continue
      if g==1 or (k%2==0 and h%2==0):S=(0,1)
      elif k%2:S=(h%2,)
      else:S=()
      for p in S:forbidden[p].append((z,y))
  for p in range(2):
    P=[]
    for z,y in sorted(forbidden[p]):
      if P and z<=P[-1][1]:
        a,b=P.pop();P.append((a,max(b,y)))
      else:P.append((z,y))
    forbidden[p]=P
  def saved(i,j):
    x=C-F(j,Q)*l;y=C-F(i,Q)*r
    return sum(max(F(0),min(y,b)-max(x,a)) for P in forbidden for a,b in P)/2
  for i in range(m-1):
    z=np.zeros(m,dtype=int)
    for j in range(i,m-1,Q): z[j]+=1;z[j+1]-=1
    add(z,-F(1,Q),-saved(i,i+1))
  e=(L-1)*Q
  add(V[e],0,min(max(f(l),f(r))/g for f in Lbounds))
  for u in range(Q):
    for d in range(1,Q+1):
      z=np.zeros(m,dtype=int)
      for i in range(u,m-d,Q):
        z[i]+=1;z[i+d]-=1
      if any(z) and u+d<m:add(z,-F(d,Q),-saved(u,u+d))
  obj=[-int(i%Q==0 and i//Q<L) for i in range(m)]+[0]
  H=min(18,int((N+l)/(C-F(m-1,Q)*l)))
  for it in range(75):
    lp=linprog(obj,[[float(x) for x in a] for a in rows],[float(b) for b in rows.values()],bounds=[(0,None)]*m+[(float(l),float(r))],method='highs-ds')
    assert lp.success
    if -lp.fun<float(goal)+1e-10:return True,-lp.fun,lp,(m,rows)
    A=lp.x[:-1];beta=lp.x[-1]
    dp=np.full((H+1,H*(m-1)+1),-1e30);pre=np.full(dp.shape,-1,dtype=int)
    dp[0,0]=0
    cuts=0
    def append(h,j,out=-1):
      nonlocal cuts
      z=np.zeros(m,dtype=int)
      if out>=0:z[out]=-1
      for k in range(h,0,-1):
        i=int(pre[k,j]);assert i>=0;z[i]+=1;j-=i
      old=len(rows)
      add(z,-1 if out<0 else 0)
      cuts+=len(rows)>old
    for h in range(1,H+1):
      end=h*(m-1)
      end0=(h-1)*(m-1)
      for i in range(m):
        z0=dp[h-1,:end0+1]+A[i]
        mask=z0>dp[h,i:i+end0+1]+1e-11
        dp[h,i:i+end0+1][mask]=z0[mask]
        pre[h,i:i+end0+1][mask]=i
      if h==1:continue
      J=max(0,ceil(Q*(h*C-N)/l-Q))
      if J<=end:
        j=J+int(np.argmax(dp[h,J:end+1]))
        if dp[h,j]>beta+1e-8:append(h,j)
      J0=ceil(Q*(h-1)*C/l)
      for k in range(min(m,end-J0+1)):
        J=J0+k
        j=J+int(np.argmax(dp[h,J:end+1]))
        if dp[h,j]>A[k]+1e-8:append(h,j,k)
    if not cuts:break
  return False,-lp.fun,lp,(m,rows)


def check(l,r,L,Q,goal,mode):
    yes,approx,lp,(m,rows)=affine(l,r,L,Q,goal,mode)
    if not yes:return None
    W=[(F(float(-w)).limit_denominator(10**7),a,b) for w,(a,b) in zip(lp.ineqlin.marginals,rows.items()) if w<-1e-10]
    assert all(w>=0 for w,a,b in W)
    C=[sum(w*a[i] for w,a,b in W) for i in range(m+1)]
    exc=sum(max(0,-C[i]) for i in range(m) if i%Q or i//Q>=L)
    exc+=sum(max(0,1-C[i]) for i in range(m) if i%Q==0 and i//Q<L)
    # All z coordinates are in [0,beta] by the coordinate bounds.
    base=sum(w*b for w,a,b in W)
    value=base+max(l*(exc-C[-1]),r*(exc-C[-1]))
    return value if value<=goal else None



if __name__=="__main__":
  for mode,hi in [('step1',F(37,54)),('odd',F(133,198))]:
    lo=F(2,3);bad=[];vals=[]
    for i in range(50):
      a=lo+(hi-lo)*i/50;b=lo+(hi-lo)*(i+1)/50
      v=check(a,b,6,8,F(1),mode)
      if v is None:v=check(a,b,6,16,F(1),mode)
      if v is None:bad.append((a,b))
      else:vals.append(v)
    assert not bad,(mode,bad)
    assert len(vals)==50
    print(mode,'PASS wider/narrower exact cells',len(vals),'max exact',max(vals),flush=True)
