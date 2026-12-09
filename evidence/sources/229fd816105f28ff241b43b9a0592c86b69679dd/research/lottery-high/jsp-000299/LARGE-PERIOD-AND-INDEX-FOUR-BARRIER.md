# JSP-000299: two structural exclusions at cap 2/5

Work alongside rank compression for Apéry potentials. This reduces two middle-cap regions but does not resolve \(q=4\) or the full even-target problem.

## Linear minimum at least \(n/5\) cannot improve on \(n/10\)

For a nonempty integer set \(A\subseteq[a,b]\) of cardinality \(k\), let \(h=b-a+1-k\) be the number of holes. Then
\[
 [2a+2h,\ 2b-2h]\cap\mathbb Z\subseteq A+A.
 \tag{1}
\]
Indeed for each prospective sum \(y\) in the displayed interval, \([a,b]\cap[y-b,y-a]\) has at least \(2h+1\) integers. No more than \(2h\) of those choices have \(x\notin A\) or \(y-x\notin A\). Repetitions are permitted here.

Now suppose \(A\subseteq[\lceil n/5\rceil,\lfloor 2n/5\rfloor]\) avoids \(n\) even with repetitions, choose \(a=\min A,\ b=\max A\), and assume \(k>n/10+2\). The interval in (1) is nonempty (since \(b-a\le n/5\)); write its endpoints \(L=2b+2-2k\) and \(U=2a+2k-2\).
Since \(3b\le 6n/5<n+2k-2\), \(n-b\ge L\). It cannot belong to \(A+A\), so \(n-b>U\), giving \(b\le n-2a-2k+1\). But
\[
 L\le2n-4a-6k+4 < n-2a < 2a+2k-2=U,
\]
using \(a\ge n/5,\ k>n/10+2\). Thus \(n=2a+x+y\) with \(x,y\in A\), impossible. We obtain an exact upper \(k\le n/10+2\) for the repeated-sums problem in this range.

For the original distinct-sum model this gives \(k\le n/10+o(n)\), because the midpoint-distinctification core in the semigroup reduction discards \(o(n)\) elements and produces a repeated-sum avoider without decreasing the minimum. This improves the earlier \(a\ge n/4\) condition. More generally, the argument shows a repeated-sum avoider with \(b\le2n/5\) cannot have simultaneously \(k>n/10+2,\ 2a+6k\ge n+4,\ 4a+2k\ge n+2\). In particular beating \(11n/100\) by a fixed linear margin forces \(a<39n/200\) for large \(n\).

## A small-height index-four quotient cannot beat \(11/100\)

Let \(a:\mathbb Z/m\to[0,1]\) be a subadditive Apéry potential with \(a_0=0,\ a_r=1\), \(4\mid m,\ r\equiv2\pmod4\). Let \(P=4\mathbb Z/m\) be the index-four subgroup and \(\beta=\max_{y\in P}a_y\). For \(0\le c\le1/2\) its objective satisfies
\[
 \frac1m\sum_x(c-a_x)_+
 \le \frac{c+(c-\beta)_+}{8}
    +\frac{(c-1+\beta)_+}{4}
    +\frac{(c-(1-\beta)/2)_+}{4}.
 \tag{2}
\]

Proof: fix \(y\in P\) of height \(\beta\); the pairing \(x\leftrightarrow y-x\) on \(P\) has weight sums at least \(\beta\). In any such pair the sum of shortfalls is at most \(c+(c-\beta)_+\): if both terms are active, use \(2c-\beta\); if at most one is active, use \(c\). This proves the first term (summing over the pairing also handles fixed points). In the class \(x\equiv2\pmod4\), \(r-x\in P\) implies \(a_x\ge1-\beta\); this proves the second term. In each odd class, \(r-2x\in P\) gives \(a_x\ge(1-\beta)/2\). The pairing \(x\leftrightarrow r-x\) stays in each individual odd class and has weight sums at least one; at most one of its two shortfalls is positive because \(2c\le1\). This gives the last term.

At \(c=2/5\), (2) is at most \(1/10\) for \(\beta\le3/5\), and equals \(3\beta/8-1/8\) for \(\beta\ge3/5\). Thus an objective \(>11/100\) forces \(\beta>47/75\). Moreover, if two sublevel sets at thresholds \(u,v\ge0\) with \(u+v<1\) have a sumset whose stabilizer has index four, then that stabilizer must be \(P\) and lies in the sumset (it contains zero), whence \(\beta\le u+v\). Thus a \(>11/100\) candidate has **no** such index-four stabilization at threshold sum at most \(47/75\).

Both exclusions are partial. A linear minimum below \(n/5\), and a small-index sumset stabilizing above the specified height, have not been excluded in general.
