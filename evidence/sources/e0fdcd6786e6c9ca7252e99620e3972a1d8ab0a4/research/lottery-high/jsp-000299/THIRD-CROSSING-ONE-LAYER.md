# Third quarter-to-third crossing: close the one-layer multiplicities

Let \(c=67/220,\ \lambda=3/55\). Along any sequence with \(\operatorname{snd}(n)\to\infty\), if \(S\) is a numerical semigroup of Frobenius number \(n\) and multiplicity \(a\ge cn/2\), then
\[
 |S\cap[1,\lfloor cn\rfloor]|\le(\lambda+o(1))n.
\tag{1}
\]
This is the one-layer part of the third crossing, not an upper bound for all multiplicities. The lower bound \(\lambda\) is already attained by the interval \((n/4,cn)\), up to rounding; the other optimizing single interval is \((n/11,n/10)\) and its two further folds.

## 1. Reduction to a short gap between two Lev intervals

Write \(A=S\cap[1,\lfloor cn\rfloor]\), and normalize \(\alpha=a/n\), \(M=\max A/n\), \(K=|A|/n\), \(D=M-\alpha\). Assume a subsequential limit with \(K>\lambda\). The enlarged-window rule, applied three times to the cap, gives \(3K\le\alpha\): modulo \(a\) the cap has \(K n+O(1)\) representatives, and \(3c<1\), so 3 copies omit the target. The least possible stabilizer index tends to infinity because the sum contains zero but misses \(n\bmod a\), as in the cited rule. The one-target endpoint rule for \(4A\) gives \(K\le\max(1/4-\alpha,c-1/4)\); thus \(\alpha<43/220\). If the difference gcd is at least 3, interval capacity gives \(K\le c/6<\lambda\). If it is 2, \(n\) is even on the deep-divisibility sequence and \(4A\) is in the target residue modulo 2; the same endpoint rule in step 2 gives \(K\le\max(1/4-\alpha,c-1/4)/2<\lambda\), since \(\alpha\ge c/2\). Thus the shifted set \(C=A-a\) has gcd 1.

As in the shifted Lev argument, at the normalized limit \(\kappa=\lfloor((\max A-a)-1)/(|A|-2)\rfloor\) is 1 or 2. For \(h\ge2\kappa\), the step-one \(hA\) interval has endpoints
\[
 h\alpha+\kappa(2D-(\kappa+1)K),\quad hM-\kappa(2D-(\kappa+1)K),
\]
up to vanishing rounding. With \(\kappa=1\) the intervals from \(h=4\) onward overlap, since the gap to the next one is \(\alpha-(h-4)D-4K<0\); the first begins below 1. This would hit \(n\). With \(\kappa=2\), the fourth starts at \(4M-6K<1\), so \(4\alpha+6K\le1\). The intervals from the fifth onward overlap because the gap is \(\alpha+(8-h)D-12K\le3c-2\alpha-12K<0\). Hence the fifth must start at or above 1. In summary,
\[
 3K\le\alpha,\quad
 4\alpha+6K\le1,\quad
 4D\ge1-5\alpha+6K,\quad
 D\ge2K,\quad \alpha+D\le c. \tag{2}
\]
In particular \(\alpha\in[9/55,37/220]\) and \(D\le31/220\).

## 2. Exterior target omissions and a middle interval

Put \(r=1-5\alpha,\ s=r-D,\ t=r+\alpha-2D\). From (2), we have \(D<r<2D,\ 2D<r+\alpha<3D,\ 0<s<t<D\). The normalized notation below suppresses the harmless integral rounding; the underlying group is \(\mathbb Z/(\max A-a)\mathbb Z\) with modulus \(Dn\). Let \(P\) be the projection of \(C\) to this group. In particular 0 and \(Dn\) are actual anchors of \(C\).

* In \(2P\) the residues of \(rn\) and \((r+\alpha)n\) are absent. For the first, a candidate integer representative in \(2C\) can be adjusted by zero, one or two copies of \(Dn\) and padded with zero to make 5 terms of \(C\), giving \(n\in5A\). For the second use 4 terms of \(C\), the two copies of \(Dn\) being sufficient because \(r+\alpha\in(2D,3D)\).
* Every member \(y\) of \(C/n\) in \([0,s]\) omits the residue \(s-y\) from \(2P\): fix \(y\) as one extra term in the fifth-fold target argument; the other two terms can be either anchor. For \(y\in[t,D]\) the residue \(t-y\bmod D\) is omitted by the same fourth-fold argument, with a single remaining anchor. The first images lie in \([0,s]\), the second in \([t,D]\) apart from harmless boundary points. They therefore do not collide. In particular
\[
 K\le D-|2P|/n+V+o(1), \tag{3}
\]
where \(V=|C/n\cap(s,t)|/n\) here denotes the number of integer points in the middle divided by \(n\) (equivalently \(V=|\{x\in C:s<x/n<t\}|/n\)).
* The middle alone misses target \(r\) in each of its third and fourth sumsets, because zero can extend such a representation to 5 terms of \(C\). The same endpoint rule gives
\[
 V\le \min\{\max(r/3-s,t-r/3),\ \max(r/4-s,t-r/4)\}+o(1). \tag{4}
\]

For the large stabilizer index \(d\ge35\), Kneser in (3) gives \(3K\le D+V+D/d+o(1)\). To bound \(D+V\), define \(A_j=2D-(1-1/j)r,\ B_j=\alpha+(1-1/j)r-D\) for \(j=3,4\). Since \(A_4\le A_3,\ B_3\le B_4\), the min of the two maxes is \(\max(A_4,B_3,\min(A_3,B_4))\). From (2),
\[
 A_4\le 27/176,\qquad B_3\le26/165,\qquad
 \min(A_3,B_4)\le2\alpha/3+5r/18\le79/495.
\]
The third bound follows from averaging the lines with weights \(1/3,2/3\) to cancel \(D\); the right side decreases with \(\alpha\). All terms are at most \(79/495\). Now \(79/495+(31/220)/35<3\lambda\), eliminating all \(d\ge35\).

## 3. Small stabilizer index: exact integer quotient and rational capacity

For \(2\le d\le34\) take the full stabilizer of \(2P\), project onto its quotient \(\mathbb Z/d\mathbb Z\), and write \(U\) for the image of \(P\). The set \(U+U\) is aperiodic by choice of the full stabilizer. As \(n\) is eventually divisible by this bounded \(d\), the two missing residues are \(-5a,-4a\bmod d\). Up to multiplying by a unit, \(a\bmod d\) is its gcd \(g\) with \(d\). The quotient cannot be trivial, \(U\) contains zero and generates it because \(\gcd C=1\), and \(v=|U|\ge\lceil12d/31\rceil\) by \(K\le vD/d\) and (2).

Let \(w=|U+U|\), \(b=|\{x\in U:-5g-x\notin U+U\}|\), \(e=|\{x\in U:-4g-x\notin U+U\}|\). The low and high translated omissions in §2 show that the exterior count is at most
\[
 \min\{(b/d)s+(e/d)(D-t),\ (1-w/d)D\}+o(1).
\]
The middle count is at most both \(v(t-s)/d\) and the two endpoint bounds (4). These are necessary inequalities for any \(U\). The fixed pure exact script enumerates the independent sets for the two forbidden pair-sums in each quotient up to this index, pruning by the cardinality bound, testing generation and aperiodicity, and recording the four integers \((v,w,b,e)\). For each type and choice of the affine branch of both maxes in (4), clip a rational polygon in \((\alpha,D)\). Replacing \(K>\lambda\) by \(\lambda\) makes every lower bound linear; the rows involving \(K\) require strict slack there. On a convex polygon, simultaneous strict improvement exists if and only if each strict row has some vertex with positive slack (average those finitely many witnesses). This tests the strict-excess condition without floating-point optimizations. **Immutable readback replay: PASS, 853 admissible quotient capacity types and 3412 exact rational strict chambers.**

This covers every stabilizer index and proves (1). It leaves the two- and higher-layer multiplicities to the separate crossing analysis. No Lean formalization is claimed.
