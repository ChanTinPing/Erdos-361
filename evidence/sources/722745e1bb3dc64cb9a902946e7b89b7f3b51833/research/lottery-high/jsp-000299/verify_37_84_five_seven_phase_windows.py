import numpy as np
from math import ceil
from fractions import Fraction as F
from scipy.optimize import linprog
from sys import argv
N=F(28,3); C=F(37,9)

def affine(l,r,L,Q,goal):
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
  for u in range(Q):
    for d in range(1,Q+1):
      z=np.zeros(m,dtype=int)
      for i in range(u,m-d,Q):
        z[i]+=1;z[i+d]-=1
      if any(z):add(z,-F(d,Q))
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


def check(l,r,L,Q,goal):
    yes,approx,lp,(m,rows)=affine(l,r,L,Q,goal)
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
  goal=F(1); count=0; vals=[]
  P={5:[(F(23,294),F(9,112)),(F(1,12),F(16,189))],
     7:[(F(23,378),F(37,588))]}
  for L,spans in P.items():
    for l,r in spans:
      l*=F(28,3);r*=F(28,3)
      pending=[(l+(r-l)*i/16,l+(r-l)*(i+1)/16,0) for i in range(16)]
      rec=[]
      while pending:
        a,b,k=pending.pop()
        v=check(a,b,L,8,goal)
        if v is None:v=check(a,b,L,24,goal)
        if v is None:
          if k>=5:
            print('UNSUPPORTED',L,a,b,float(a),float(b),flush=True); raise SystemExit(1)
          mid=(a+b)/2;pending.extend([(a,mid,k+1),(mid,b,k+1)])
        else:
          vals.append(v);count+=1;rec.append((a,b))
      rec.sort()
      assert rec[0][0]==l and rec[-1][1]==r
      assert all(x[1]==y[0] for x,y in zip(rec,rec[1:]))
      print('L',L,'cumulative',count,'max exact',float(max(vals)),flush=True)
  print('PASS:',count,'chambers')
