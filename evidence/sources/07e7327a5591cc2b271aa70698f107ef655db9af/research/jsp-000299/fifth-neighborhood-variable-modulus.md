# The small-cap formula extends through \(c=1/5\)

For an integer \(n>0\), let \(F(n,E)\) denote the maximum size of a set of positive integers at most \(E\) with no distinct subset sum equal to \(n\), as in JSP-000299 / Erdős #361. For \(1/6\le c\le1/5\) we prove
\[
\begin{split}
\liminf_n F(n,\lfloor cn\rfloor)/n&=\max(1/42,c-1/6),\\
\liminf_n F(n,\lfloor(1-c)n\rfloor)/n&=\max(1/42,c-1/6)+1/2-c.
\end{split}
\tag{1}
\]
These are actual limits along every sequence with \(\operatorname{snd}(n)\to\infty\). This extends the exact formula on the previously covered real interval \(0<c\le1/6\) and its reflection; it does not settle the full limit set at arbitrary cutoffs. No Lean verification is claimed.

## 1. Formulation and the easy bands

Write \(S\) for a numerical semigroup of Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(K(E)=|S\cap[1,E]|\), and \(q=\operatorname{snd}(n)\), the smallest positive integer not dividing \(n\). We prove, uniformly for \(1/6\le c\le1/5\),
\[
 K(\lfloor cn\rfloor)\le n\max(1/42,c-1/6)+O(n/q+1). \tag{2}
\]
The lower bounds are the integer points in \((n/7,n/6)\) or \((n/6,n/5)\) up to the cap. No sum of any number of points of either interval, including repetitions, equals \(n\). They generate semigroups of Frobenius \(n\) after adjoining all integers \(>n\). The only cap needed for (2) is the crossing \(c_0=4/21\): the bound there is \(n/42+O(n/q+1)\), which extends left by monotonicity and right by adding at most the number of positions between the caps. The right-hand extension is \(n/42+n(c-c_0)+O(n/q+1)=n(c-1/6)+O(n/q+1)\).

Henceforth \(c=c_0\), \(E=\lfloor c_0 n\rfloor\), \(\alpha=a/n\), and \(K=K(E)\). We use the enlarged-window Kneser rule and the balanced-index coupling from the previous real-cap proof. If \(R_b(h)\) denotes the residues modulo any positive \(b\in S\) whose Apéry minima are at most \(h\), then any \(T\ge2\) nonnegative integral thresholds of total strictly less than \(n+b\) give
\[
 \sum_i |R_b(h_i)|\le b+(T-2)b/q. \tag{3}
\]
Indeed the residue sum omits \(n\bmod b\), since witnesses of total less than \(n+b\) and in that residue can be padded by copies of \(b\) to reach \(n\). The residue sum contains \(0\). Its stabilizer has index \(d\mid b\) with \(d\nmid n\) (otherwise the stabilizer itself contains the target), and hence \(d\ge q\). Kneser and the omitted entire target coset imply (3).

For \(\alpha\le\eta\) with fixed sufficiently small \(\eta>0\), the continuous average on ten thresholds in \([0,c_0]\), using five reflection pairs, has total \(5c_0<1\). The Apéry averaging and rounding estimate gives \(K/n\le c_0/10+3\alpha/8+O(1/q+1/n)\), strictly within \(1/42+O(1/q+1/n)\) for a fixed choice of \(\eta\).

If \(\eta\le\alpha\le c_0/3\), choose \(L\ge3\) with \(c_0/(L+1)\le\alpha\le c_0/L\). For \(T=7\) or 8, put \(J=\lfloor T(L-1)/2\rfloor\). The same balanced tuples at the truncated cap \(E'=\min(E,\lfloor(n+(J+1)a-1)/T\rfloor)\) give
\[
 K/n\le\frac{\alpha L}{T}+
 \left(c_0-\frac{1+(J+1)\alpha}{T}\right)_++O(1/q+1/n). \tag{4}
\]
In detail each tuple contributes \(T\) thresholds from \(E'-ia\), \(0\le i<L\), their index total at least \(J\). Every threshold is nonnegative for large \(n\): the untruncated cap exceeds \((L-1)a\), and \(\alpha(T(L-1)-(J+1))\le c_0T/2<1\). The omitted layers have thresholds at most \(a\), containing at most residue 0. Each included layer has expected coefficient \(T/L\) by the coupling, so (3) bounds the count in \(E'\); at most \(E-E'\) points were removed, giving (4). The bounded number of layers and floor errors are absolute, since \(\alpha\ge\eta\). For \(\alpha\le1/(6L)\) take \(T=7\); \(J+1-L\ge L+1\) for \(L\ge3\). If the positive part vanishes, \(\alpha L/7\le1/42\). Otherwise the right-hand main term is at most \(c_0-(1+c_0)/7\le c_0-1/6=1/42\). For \(\alpha\ge1/(6L)\) take \(T=8\); \(J+1-L=3L-3\ge2L\). The main term is at most \(c_0/8=1/42\) when untruncated, and otherwise at most \(c_0-(1+1/3)/8=1/42\).

If \(c_0/2\le\alpha\le1/7\), the truncated single-layer proof from the linked real-cap theorem gives \(K/n\le\max(\alpha/6,c_0-1/6)+O(1/q+1/n)=1/42+O(1/q+1/n)\). If \(\alpha\ge1/7\), the single-target repeated-sum endpoint bound with six summands gives \(K\le\max(n/6-a,E-n/6)+O(1)\) when the selected set is nonempty, again at most \(n/42+O(1)\).

## 2. The adjustable Apéry modulus

We now have just \(c_0/3\le\alpha\le c_0/2\). The new observation is that the truncated single-layer argument can use **any** positive \(b\in S\), while the physical lower bound on an occupied point remains \(a\).

Suppose
\[
 (n-6a)/5\le b\le n/7,\qquad b\in S. \tag{5}
\]
Take \(E_b=\min(E,\lfloor(n+b-1)/6\rfloor)\). Since \(n+b\le6(a+b)\), one has \(E_b<a+b\). All positive \(S\) points up to \(E_b\) are at least \(a\), so no two of them are congruent modulo \(b\). Their number is thus at most \(|R_b(E_b)|\), including the possible residue-zero point. Also \(6E_b<n+b\); apply (3) to six copies and add at most \(E-E_b\). This yields
\[
 K\le b/6+\big(E-(n+b)/6\big)_++O(n/q+1)
 \le n/42+O(n/q+1), \tag{6}
\]
because \(b/6\le n/42\) and \(E-n/6\le n/42\). Therefore a set violating the target bound (with a sufficiently large absolute error constant) has **no** member \(b\) in (5).

Measure the rest of the proof in units \(n/42\), writing \(\beta=42a/n\in[8/3,4]\), so the cap is at most 8 in these units. For \(\beta\ge42/11\), the choice \(b=a\) in (5) is available, proving the result directly. For \(\beta<42/11\), write
\[
 P=S\cap[a,E-a],\qquad x=|R_a(E)|/a,\qquad y=|R_a(E-a)|/a .
\]
Counting Apéry layers gives \(42K/n\le\beta(x+y)+O(1/n)\). If (6) has not already applied, no positive member of \(S\) lies in the scaled interval \([(42-6\beta)/5,6]\). Since \(E-a\) in these units is at most \(8-\beta<6\), all of \(P\) lies in
\[
  \left[\beta,\ (42-6\beta)/5\right] \quad\text{in units }n/42.
\tag{7}
\]
The endpoint bound with eleven summands now gives
\[
 \beta y \le 42|P|/n+O(1/n)
 \le \frac65(42/11-\beta)+O(1/n). \tag{8}
\]
Indeed the two distances from \(42/11\) to the endpoints of (7) are \(42/11-\beta\) and \(6(42/11-\beta)/5\). The first inequality uses that each nonzero residue in \(R_a(E-a)\) has an actual representative in \(P\). The empty \(P\) case is automatic.

For \(\beta\ge7/2\), the row \(4x+3y\le1+O(1/q+1/n)\) follows from (3): the seven thresholds consist of four at \(E\) and three at \(E-a\), with total at most \(n+a\) since \(56\le42+4\beta\) in the scaled units. Decrease the thresholds by one if needed, retaining zero and losing at most one residue per copy. Now
\[
 42K/n\le\beta/4+\beta y/4+O(1/q+1/n)
 \le \frac{252/11-\beta}{20}+O(1/q+1/n)
 <1+O(1/q+1/n);
\]
the strict margin is uniform for \(\beta\ge7/2\).

For \(8/3\le\beta\le7/2\), the lower part of the two-layer band uses only (3). A row \((u,v)\) meaning \(ux+vy\le1+O(1/q+1/n)\) is valid whenever \(8(u+v)-42\le(v+1)\beta\), with the same harmless decrease-by-one convention. The weighted rows below each give coefficient 1 on both \(x,y\), and the sum of their weights times the right endpoint of the band is 1:
\[
\begin{array}{c|c|c}
\beta\text{ range}&\text{weighted rows}&\text{sum of weights}\\\hline
[8/3,3] & (3,3)/3 &1/3\\
[3,10/3] & (3,4)/5+(4,2)/10 &3/10\\
[10/3,7/2] & (2,6)/7+(5,1)/7 &2/7 .
\end{array}
\]
The rows in these three lines require respectively \(\beta\ge 6/4\), \(\beta\ge\max(14/5,6/3)\), and \(\beta\ge\max(22/7,6/2)\). Thus the two-layer range, and therefore (2), is complete.

## 3. Transfer

The distinct-to-semigroup upper transfer and the exact semigroup reflection lose \(o(n)\) uniformly in the cap for the original set problem. On every sequence with \(q\to\infty\), (2) matches the universal lower construction. Such sequences exist, so the resulting limits also give the unrestricted liminf. Complementary reflection adds \(1/2-c\) at cap \(1-c\), as claimed in (1).
