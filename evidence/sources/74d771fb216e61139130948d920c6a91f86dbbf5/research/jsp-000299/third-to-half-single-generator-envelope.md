# The exact single-generator-interval lower envelope between \(1/3\) and \(1/2\)

For JSP-000299 / Erdős #361 let \(f_c(n)=F(n,\lfloor cn\rfloor)\) be the original distinct subset-sum avoidance maximum. The following is an unconditional lower bound for \(\liminf_n f_c(n)/n\) and is optimal among numerical semigroups generated from the integer points of one scaled open real interval whose repeated sums avoid the target, with all integers \(>n\) adjoined. It is **not** an upper bound on unrestricted sets or semigroups.

| Range | Lower envelope \(B(c)\) | One optimal generator interval |
|---|---|---|
| \([1/3,23/60]\) | \(1/12\) | \((1/4,1/3)\) |
| \([23/60,2/5]\) | \(c-3/10\) | \((1/6,1/5)\) |
| \([2/5,59/140]\) | \(1/10\) | \((1/6,1/5)\) |
| \([59/140,3/7]\) | \(c-9/28\) | \((1/8,1/7)\) |
| \([3/7,37/84]\) | \(3/28\) | \((1/8,1/7)\) |
| \([37/84,1/2]\) | \(c-1/3\) | \((1/3,1/2)\) |

Some other generator intervals tie on subintervals. In particular this does not claim uniqueness of a generator, even within the construction class. The uniform reflection identity adds \(1/2-c\) on the other half. For comparison, the single-interval envelope between \(1/4\) and \(1/3\) has a different set of three crossings.

Any admissible real generating interval misses all reciprocals \(1/s\), and hence sits inside an adjacent-length interval \(I_s=(1/(s+1),1/s)\) or lies above 1 and is irrelevant. With fixed \(s\), its integer points scaled by \(n\) generate \(k\)-sum bands \((k/(s+1),k/s)\) up to \(O_s(1/n)\) in the endpoints. These bands are disjoint below \(1/2\); \(k\le s\) cannot hit the target from below and \(k>s\) cannot hit it from above. Thus the optimal count rate within each I_s is
\[
 b_s(c)=\sum_{1\le k\le\lfloor c(s+1)\rfloor}
         \big(\min(c,k/s)-k/(s+1)\big)_+ .
\]
For \(s\ge40\), use \(b_s(c)\le c^2/2+(c^2+c)/(2s)\). On each proposed segment \([u,v]\), concavity gives \(B(c)-c^2/2\ge\min(B(u)-u^2/2,B(v)-v^2/2)\), and the correction is at most \((v^2+v)/80\). The six lower gap bounds are \(71/7200,71/7200,439/39200,439/39200,143/14112,143/14112\); the corresponding correction bounds are \(1909/288000,7/1000,11741/1568000,3/392,4477/564480,3/320\), all strictly smaller. For \(s<40\) the exact rational check below compares all union breakpoints and verifies attainment by the indicated generating intervals.

~~~python
from fractions import Fraction as Q
cuts = [Q(1,3), Q(23,60), Q(2,5), Q(59,140), Q(3,7), Q(37,84), Q(1,2)]
winners = [3,5,5,7,7,2]
def envelope(i,c):
    return [Q(1,12),c-Q(3,10),Q(1,10),c-Q(9,28),Q(3,28),c-Q(1,3)][i]
def rate(s,c):
    return sum(max(Q(0),min(c,Q(k,s))-Q(k,s+1))
               for k in range(1,int(c*(s+1))+1))
for i,(u,v) in enumerate(zip(cuts,cuts[1:])):
    for s in range(2,40):
        pts={u,v}
        for k in range(1,s+1):
            pts.update(t for t in (Q(k,s),Q(k,s+1)) if u<=t<=v)
        for t in pts:
            assert rate(s,t)<=envelope(i,t)
            if s==winners[i]:
                assert rate(s,t)==envelope(i,t)
    assert min(envelope(i,t)-t*t/2 for t in (u,v))>(v*v+v)/80
~~~

Thus, *if* this envelope is exact for the unrestricted liminf, it suffices to prove upper bounds at three crossings: \(23/60,59/140,37/84\). Monotonicity to the left and at most one added chosen point per added integer to the right of each crossing would prove the accompanying flat and slope-one segments. The exact endpoint \(c=2/5\) alone does not supply the upper bounds at its neighboring crossings.
