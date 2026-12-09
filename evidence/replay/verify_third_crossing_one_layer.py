from math import gcd
from itertools import product
from fractions import Fraction as F
c=F(67,220); L=F(3,55)
def enums(d,g):
    st,tt=(-5*g)%d,(-4*g)%d
    if st==0 or tt==0:return {}
    V=(1<<d)-1
    first=V; ne=[0]*d
    for i in range(d):
        for r in (st,tt):
            j=(r-i)%d
            if j==i:first &= ~(1<<i)
            else:ne[i]|=1<<j
    first&=~(ne[0]|1)
    minv=(12*d+30)//31
    T={}
    def recur(m,U,k):
        if m.bit_count()+k<minv:return
        if not m:
            if k<minv:return
            h=d
            Q=0;xs=[]
            W=U
            while W:
                l=W & -W;W-=l;i=l.bit_length()-1;xs.append(i)
                h=gcd(h,i)
                Q|=((U<<i)|(U>>(d-i))) & V
            if h!=1:return
            if any(((Q<<i)|(Q>>(d-i)))&V==Q for i in (d//p for p in range(2,d+1) if d%p==0)):
                return
            ps=sum(1 for i in xs if (Q>>((st-i)%d))&1==0)
            pt=sum(1 for i in xs if (Q>>((tt-i)%d))&1==0)
            T.setdefault((k,Q.bit_count(),ps,pt),xs)
            return
        l=m & -m;i=l.bit_length()-1;m-=l
        recur(m&~ne[i],U|l,k+1)
        recur(m,U,k)
    recur(first,1,1)
    return T


# First two coordinates here are alpha=a/n and D=(M-a)/n.
# Affine form (constant, alpha coefficient, D coefficient).
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(x,k): return tuple(k*a for a in x)
def sub(x,y): return plus(x,scale(y,-1))
def f(x,p): return x[0]+x[1]*p[0]+x[2]*p[1]

def clip(P,g):
    new=[]
    for p,q in zip(P,P[1:]+P[:1]):
        x,y=f(g,p),f(g,q)
        if x>=0:new.append(p)
        if x*y<0:new.append(tuple((x*b-y*a)/(x-y) for a,b in zip(p,q)))
    return list(dict.fromkeys(new))

def strict_possible(d,key,branch):
    v,w,b,e=key
    one=(F(1),F(0),F(0))
    a=(F(0),F(1),F(0))
    D=(F(0),F(0),F(1))
    con=lambda p:scale(one,p)
    r=sub(one,scale(a,5))
    s=sub(r,D)
    t=sub(plus(r,a),scale(D,2))
    width=sub(t,s)
    weak=[sub(con(c),plus(a,D)),s,width,sub(D,t)]
    strict=[
        sub(a,con(3*L)),
        sub(sub(one,scale(a,4)),con(6*L)),
        sub(D,con(2*L)),
        sub(sub(scale(D,4),r),con(6*L)),
        sub(scale(D,F(v,d)),con(L)),
    ]
    ext=[plus(scale(s,F(b,d)),scale(sub(D,t),F(e,d))),scale(D,F(d-w,d))]
    mid=[scale(width,F(v,d))]
    for k,which in zip((3,4),branch):
        target=scale(r,F(1,k))
        mid.append(sub(target,s) if which==0 else sub(t,target))
    strict += [sub(plus(x,y),con(L)) for x in ext for y in mid]
    al,ar=3*L,(1-6*L)/4
    P=[(al,F(0)),(ar,F(0)),(ar,c),(al,c)]
    for g in weak+strict:
        P=clip(P,g)
        if not P:return False
    # Satisfying every strict inequality somewhere on a convex polygon
    # implies simultaneous strict satisfaction, by averaging witnesses.
    return all(max(f(g,p) for p in P)>0 for g in strict)

if __name__=="__main__":
    classes=chambers=0
    for d in range(2,35):
        keys=set()
        for g in range(1,d):
            if d%g==0:keys.update(enums(d,g))
        for key in sorted(keys):
            classes+=1
            for bits in product((0,1),repeat=2):
                assert not strict_possible(d,key,bits),(d,key,bits)
                chambers+=1
    print(f'PASS: {classes} admissible quotient capacity types; {chambers} exact rational strict chambers.')
