# The optimal single-generating-interval lower bound between 1/4 and 1/3

For the original distinct-subset extremum at any prescribed \(1/4\le c\le1/3\), the following \(B(c)\) is an unconditional lower bound for \(\liminf F(n,\lfloor cn\rfloor)/n\). It is also exactly the best first-order lower bound throughout this range obtained by generating a numerical semigroup from a single open **real interval** of positive reals (scaled by \(n\)) whose repeated sums avoid 1, then adding all integers \(>n\). This is a construction-class optimization, **not** an upper bound for the original problem.

| Cap range | \(B(c)\) | An optimizing adjacent-length interval |
|---|---|---|
| \([1/4,79/280]\) | \(1/20\) | \((1/5,1/4)\) |
| \([79/280,2/7]\) | \(c-13/56\) | \((1/8,1/7)\) |
| \([2/7,921/3080]\) | \(3/56\) | \((1/8,1/7)\) |
| \([921/3080,3/10]\) | \(c-27/110\) | \((1/11,1/10)\) |
| \([3/10,67/220]\) | \(3/55\) | \((1/11,1/10)\) |
| \([67/220,1/3]\) | \(c-1/4\) | \((1/4,1/3)\) |

For example at \(c=3/10\), the three retained intervals are \((1/11,1/10)\), \((2/11,2/10)\), and \((3/11,3/10)\). Their total width is \(3/55>3/56\), strictly outperforming the two bands from \((1/8,1/7)\) there. The lower bound reflects by adding \(1/2-c\) to give the corresponding cap \(1-c\), by uniform reflection. This continues the full real-cap liminf theorem through \(1/4\) as a lower bound only.

## Proof of construction and envelope

For a fixed integer \(s\ge2\), choose the integer generators in \((n/(s+1),n/s)\). Every sum of at most \(s\) generators is \(<n\), every sum of at least \(s+1\) is \(>n\). Adjoining all integers \(>n\) makes a numerical semigroup without introducing \(n\). Consecutive integers in the generator interval generate consecutive integers within each \(k\)-fold sum interval, up to \(O_s(1)\) rounding loss. In fact the scaled \(k\)-fold sum interval is \((k/(s+1),k/s)\) to \(O_s(1/n)\) in its endpoints. None of the relevant intervals overlap: if \(k/s\ge(k+1)/(s+1)\), then \(k\ge s\), and the cap is at most \(1/3\). Thus the asymptotic count rate at cap \(c\) is exactly
\[
 b_s(c)=\sum_{1\le k\le \lfloor c(s+1)\rfloor}
       \left(\min\{c,k/s\}-\frac{k}{s+1}\right)_+.
\]
Any single connected nonempty open real interval \(I\) with repeated sums avoiding 1 must avoid all \(1/s\) itself (otherwise \(s\) equal terms hit 1). It therefore fits in one adjacent interval, or is entirely above 1 and irrelevant; the \(s=1\) adjacent interval is above every cap in this note. Enlarging to the whole adjacent interval can only increase the lower bound. Therefore optimizing \(b_s\) suffices for this precise construction class.

The asserted envelope is the pointwise maximum of \(b_4,b_7,b_{10},b_3\); their breakpoints give the table. To check that all others lie below, first notice
\[
 b_s(c)\le \frac{\lfloor c(s+1)\rfloor(\lfloor c(s+1)\rfloor+1)}{2s(s+1)}
        \le \frac{c^2}{2}+\frac{c^2+c}{2s}.
\]
For \(s\ge40\) and \(c\in[1/4,3/10]\), this is at most \(.049875<1/20\). On \(c\in[3/10,31/100]\), it is at most \(.05312625<3/55\). On \([31/100,1/3]\), \(c-1/4-c^2/2\) is increasing and at least \(.01195>1/180\), while \((c^2+c)/(2s)\le1/180\). This disposes of every \(s\ge40\).

For \(2\le s<40\), both functions are piecewise linear. The short exact-rational verifier below checks all union breakpoints, which is sufficient to prove the inequality on every intervening interval. It also checks the equality claimed for the proposed optimizing intervals along each entire segment.

~~~python
from fractions import Fraction as Q

breaks = [Q(1,4), Q(79,280), Q(2,7), Q(921,3080),
          Q(3,10), Q(67,220), Q(1,3)]
winners = [4, 7, 7, 10, 10, 3]

def line(i, c):
    return [Q(1,20), c-Q(13,56), Q(3,56), c-Q(27,110),
            Q(3,55), c-Q(1,4)][i]

def rate(s, c):
    return sum(max(Q(0), min(c,Q(k,s))-Q(k,s+1))
               for k in range(1,int(c*(s+1))+1))

for i,(a,b) in enumerate(zip(breaks,breaks[1:])):
    for s in range(2,40):
        points = {a,b}
        for k in range(1,s+1):
            points.update(t for t in (Q(k,s),Q(k,s+1)) if a<=t<=b)
        for t in points:
            assert rate(s,t)<=line(i,t)
            if s==winners[i]:
                assert rate(s,t)==line(i,t)
~~~

If the lower envelope turns out to be exact for the unrestricted problem, only three upper-bound caps need to be proved: \(79/280,921/3080,67/220\). Each is the right end of a flat segment immediately followed by a slope-one segment. From such an upper bound the flat segment follows by monotonicity, and the slope-one segment by allowing at most one added selected point per added available integer. Known exact values at other isolated caps do not on their own prove these three upper bounds.
