# JSP-000299: exact lower limits at c=2/5 and c=3/5

Write \(F(n,E)\) for the largest size of a subset of \([1,E]\) avoiding \(n\) as a sum of distinct elements, and \(f_c(n)=F(n,\lfloor cn\rfloor)\). Then
\[
\boxed{\liminf_{n\to\infty}\frac{f_{2/5}(n)}n=\frac1{10},\qquad
\liminf_{n\to\infty}\frac{f_{3/5}(n)}n=\frac15 .}
\tag{1}
\]
Moreover, \(f_{2/5}(n)/n\to1/10\) along **every** sequence with \(\operatorname{snd}(n)\to\infty\), and \(f_{3/5}(n)/n\to1/5\) on the same sequences. These are complete new cap instances of [Matijasevick Problem 9.3](https://arxiv.org/html/2611.17205v1#S9), not a determination of the full limit sets or of every \(c\).

The arithmetic input is a finite estimate for numerical semigroups. For \(n\) even, if \(S\) is any numerical semigroup of Frobenius number \(n\), then
\[
|S\cap[1,\lfloor2n/5\rfloor]|\le \frac n{10}+
\frac{6n}{25\operatorname{snd}(n)}+O(1).
\tag{2}
\]
All constants in the additive \(O(1)\) here are absolute. The proof combines the two-band lower construction and small-depth Apéry observations from the other seats (see the lower-multiplicity independent ledger), the Apéry/Kneser reduction, and the large-multiplicity proof. The table below is made of exact rational certificates; no optimization solver or formal Lean verification is required.

## 1. Uniform construction

Take the integer interval \(I=(n/6,n/5)\cap\mathbb Z\) as generators, and adjoin every integer above \(n\). A positive sum of at most five \(I\)-terms is below \(n\), and one of at least six \(I\)-terms is above \(n\), even allowing repetition. Thus the generated semigroup has Frobenius number \(n\). The disjoint bands \(I,2I\) are contained in \([1,\lfloor2n/5\rfloor]\), contributing
\[
|I|+|2I|=n/30+n/15+O(1)=n/10+O(1).
\tag{3}
\]
This is a lower bound for the distinct-subset problem as well, and applies to every \(n\).

## 2. Exact discrete Apéry counting and the enlarged window n+a

Let \(a=\min(S\setminus\{0\})\), \(\alpha=a/n\), \(E=\lfloor2n/5\rfloor\), and \(d_*=\min\{d:d\mid a,\ d\nmid n\}\). It exists because \(a\nmid n\). In particular \(d_*\ge\operatorname{snd}(n)\). For residues \(u\bmod a\), let \(w_u\) be the least element of \(S\) in the residue, and for integer \(b\) put
\[
R(b)=\{u\bmod a:w_u\le b\}
\quad\text{(empty if \(b<0\))},\qquad x_j=|R(E-ja)|/a.
\]
Each residue contributes \(w_u,w_u+a,\ldots\), so the **exact** count is
\[
|S\cap[1,E]|=\sum_{j\ge0}|R(E-ja)|-1.
\tag{4}
\]
In the interval \(\alpha\in[1/20,1/6]\), take a number of layers \(L\) such that \(2/[5(L+1)]\le\alpha\le2/(5L)\). If \(j\ge L\), \(E-ja\le a\), and its nonnegative contribution in (4) is at most one, since only residue 0 can have \(w_u\le a\). There are at most nine nonnegative thresholds, so
\[
|S\cap[1,E]|\le a\sum_{j=0}^{L-1}x_j+O(1).
\tag{5}
\]
The inclusive bounds on \(\alpha\) allow using either adjacent row at a boundary.

Let \(\mathbf u=(u_0,\ldots,u_{L-1})\) be nonnegative integer coefficients of total \(U=\sum_j u_j\ge2\). The following condition certifies one linear inequality:
\[
\sum_{j=0}^{L-1}u_j(2/5-j\alpha)\le1+\alpha
\quad\Longrightarrow\quad
\sum_j u_j x_j\le1+\frac{U-2}{d_*}+\frac{U}{a}.
\tag{6}
\]
Indeed replace each active threshold \(E-ja\) by \(E-ja-1\), losing at most **one residue** from that layer because only the integer \(E-ja\) itself is newly excluded. All thresholds in these \(L\) layers remain nonnegative since \(E-(L-1)a\ge a\) under our range condition (with integer rounding), so their residue sets contain 0. Take the sumset in \(\mathbb Z/a\mathbb Z\) of \(u_j\) copies of each reduced layer. This sumset avoids \(n\bmod a\): if the residue occurred, its witnesses would have total at most \(\sum_j u_j(E-ja-1)<n+a\). As the total is congruent to \(n\bmod a\), it is at most \(n\). Add a nonnegative multiple of \(a\), in \(S\), to reach \(n\), contradiction. This explains why the permissible total threshold is \(n+a\) rather than \(n\); the decrease by one per layer handles equality exactly.

If \(H\) stabilizes the sumset, then \(H\) is the subgroup of multiples of its index \(d\mid a\), and \(H\) is contained in the sumset because 0 belongs. Thus \(d\nmid n\), and the entire \(H\)-coset of \(n\) is missing. By Kneser, the sum of the set cardinalities is at most \(a+(U-2)|H|\). Since \(|H|/a=1/d\le1/d_*\), adding back the at most \(U\) deleted appearances gives (6). More explicitly, Kneser gives \(|X|\ge\sum |\widetilde R_j+H|-(U-1)|H|\) counting repetitions of the sets, while \(|X|\le a-|H|\); these are the same two estimates as in the earlier Apéry reduction.

## 3. Rational certificates over the full intermediate range

A tuple \(\mathbf u\) of total \(U\) is valid in (6) on \(\alpha\ge[(2U/5)-1]/(1+\sum_j j u_j)\). The certificates below are just positive weighted sums of (6) with coefficient vector exactly \((1,\ldots,1)\). Denote the sums of their weights by \(B\) and the weighted sums of \(U-2\) by \(C\); equations (5)–(6) then give
\[
|S\cap[1,E]|\le n\alpha B+\frac{n\alpha C}{d_*}+O(1).
\tag{7}
\]
All tuple sizes, weights and layer counts are bounded absolute constants, so the rounding term is uniform.

For \(L=7,6,5\), use the entire band \(2/[5(L+1)]\le\alpha\le2/(5L)\). For each \(j=0,\ldots,L-1\) take a quadruple consisting of two \(j\)-layers and two \(L-1-j\)-layers (four copies of the same layer if they coincide). It is valid because \(8/5-2(L-1)\alpha\le1+\alpha\): at the band's lower endpoint this reduces to \(4(2L-1)\ge6(L+1)\), equivalently \(L\ge5\). Give each of these \(L\) certificates weight \(1/4\); every coordinate then has total coefficient 1. Thus \(B=L/4,\ C=L/2\), and \(\alpha B\le1/10,\ \alpha C\le1/5\).

The remaining rows are:

| Layers \(L\) | Closed interval for \(\alpha\) | Weighted tuple certificates | \(B\) | \(C\) |
|---|---|---|---:|---:|
| 4 | \([2/25,3/35]\) | \((2,0,1,0)/2+(0,2,0,2)/2+(0,0,4,0)/8\) | \(9/8\) | \(7/4\) |
| 4 | \([3/35,1/10]\) | \((1,1,1,1)\) | \(1\) | \(2\) |
| 3 | \([1/10,3/25]\) | \((2,1,0)/2+(0,1,4)/4+(0,3,0)/12\) | \(5/6\) | \(4/3\) |
| 3 | \([3/25,2/15]\) | \((0,4,0)/4+(2,0,2)/2\) | \(3/4\) | \(3/2\) |
| 2 | \([2/15,4/25]\) | \((2,1)/2+(0,4)/8\) | \(5/8\) | \(3/4\) |
| 2 | \([4/25,1/6]\) | \(2(2,1)/5+(1,3)/5\) | \(3/5\) | \(4/5\) |

For explicit verification of all tuple thresholds, the first row requires \(\alpha\ge1/15\); the second \(\alpha\ge3/35\); the third \(\alpha\ge1/10\); the fourth \(\alpha\ge3/25\); the fifth \(\alpha\ge3/25\); the sixth \(\alpha\ge3/20\). These requirements follow from the formula above and are no larger than their listed left endpoints. In every row \(\alpha_{\rm right}B\le1/10\) and \(\alpha_{\rm right}C\le1/5\). Together with the three mirror bands, this gives one uniform conclusion on \([1/20,1/6]\):
\[
|S\cap[1,E]|\le n/10+n/(5d_*)+O(1).
\tag{8}
\]

## 4. The two outer ranges and the original distinct subsets

For \(a/n\le1/20\), (1) of the Apéry averaging note at \(\ell=5\) gives
\[
|S\cap[1,E]|
\le (2/25)n+\frac{6n}{25d_*}+\frac{3a}{8}+1
\le \frac n{10}+\frac{6n}{25d_*}+O(1)
\]
because \(2/25+3/(8\cdot20)=79/800<1/10\). For \(a/n\ge1/6\), the large-multiplicity theorem, valid for every even \(n\), gives \(n/10+O(1)\). These and (8) imply (2).

Let \(G(n,E)\) be the maximum of this semigroup count over \(S\). The uniform transfer to the distinct-sum extremum gives \(G\le F\le G+o(n)\) uniformly, so (2) and (3) give \(f_{2/5}(n)/n\to1/10\) along any \(\operatorname{snd}(n)\to\infty\) (eventually even). Such a sequence exists, for example \(n=\operatorname{lcm}(1,\ldots,j)\) as \(j\to\infty\). On the other hand (3) lower-bounds every \(n\), proving the first liminf in (1). The same transfer also gives \(f_c(n)/n-f_{1-c}(n)/n=c-1/2+o(1)\) for all \(n\), so at \(c=3/5\) it adds \(1/10\), proving the second liminf and its convergence on the same sequences.
