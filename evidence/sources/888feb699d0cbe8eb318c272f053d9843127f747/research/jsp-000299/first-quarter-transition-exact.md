# Exact first transition above the quarter cap

For JSP-000299 / Erdős #361, let \(F(n,E)\) be the extremal distinct-subset-sum avoidance count, and \(f_c(n)=F(n,\lfloor cn\rfloor)\). We prove
\[
 \liminf_n f_c(n)/n=
 \begin{cases}
 1/20,&1/4\le c\le79/280,\\
 c-13/56,&79/280\le c\le2/7.
 \end{cases} \tag{1}
\]
At all these caps the same rates are limits along every sequence with \(\operatorname{snd}(n)\to\infty\). Complementary caps \(1-c\) add \(1/2-c\), giving the reflected band on \([5/7,3/4]\). Combined with the earlier real-cap formula, this determines the liminf throughout \(0<c\le2/7\) and \(5/7\le c<1\). It is not a determination of the other cluster values or all classes with fixed least nondivisor on these open cap intervals. No Lean verification is claimed.

Only the upper at \(c_*=79/280\) needs proof. Monotonicity then covers the flat segment, and cap Lipschitzness covers the rising segment. The matching lower bounds are the one- and two-band interval constructions: integer generators in \((n/5,n/4)\), or those in \((n/8,n/7)\) together with their double sums below the cap. The uniform semigroup-to-distinct transfer and reflection then applies.

## 1. Reduction and easy multiplicities

Let \(S\) be a numerical semigroup of Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor c_*n\rfloor\), \(K=|S\cap[1,E]|\), and \(q=\operatorname{snd}(n)\). We prove \(K\le n/20+O(n/q+1)\). If \(n\) is odd then \(q=2\) and the permitted error absorbs the count, so we may assume \(n\) even. In the rest of the proof positions and counts are scaled in units of \(n/20\), so the target is 20, the cap is at most \(C=79/14\), and the least positive position is \(\beta=20a/n\).

For a band \(C/(L+1)\le\beta\le C/L\) bounded away from zero, put \(x_i=|R_a(E-ia)|/a\) for the Apéry sublevel sets modulo \(a\). The scaled count is \(\beta\sum_{i<L}x_i+O(1/n)\) by the full layer count and the fact that all omitted nonnegative sublevels have at most one residue. A row \((u_0,\ldots,u_{L-1})\) gives \(\sum u_i x_i\le1+O(1/q+1/n)\) whenever \(\sum_i u_i(C-i\beta)\le20+\beta\), by the enlarged Apéry Kneser rule. In the underlying integer units one can reduce the cutoff of each layer by 1 to make the total strict, preserving residue 0 and losing at most one residue per copy. A sum in the target residue below \(n+a\) would pad to \(n\) by copies of \(a\), forbidden; the index of the stabilizer is therefore at least \(q\).

The continuous Apéry bound, averaging on seven thresholds in \([0,c_*]\), gives scaled count at most \(C/7+3\beta/8+O(1/q+1/n)\). This closes small \(\beta\), since \(C/7<1\); all subsequent \(L\) are bounded. For any \(T\ge2\) and \(J=\lfloor T(L-1)/2\rfloor\) the balanced truncated budget gives
\[
 20K/n \le \frac{\beta L}{T}
   +\left(C-\frac{20+(J+1)\beta}{T}\right)_+
   +O(1/q+1/n) . \tag{2}
\]
All uses have \(T\in\{5,6\}\), so the truncated cap has every included sublevel nonnegative for large \(n\), by \(Tc_*/2<1\). As usual count at the truncated cap and add at most the positions lost in truncation.

For \(T=6\), \(J=3(L-1)\), and the positive-part branch in (2) has main term \(C-10/3-(L-1)\beta/3\). For \(L\ge6\) this is at most \((2C/3)(1+1/(L+1))-10/3\le1\); the untruncated main term is at most \(C/6<1\). For \(L=5\), the same upper works from \(\beta=55/56\); the entire lower part up to that point uses \(T=5\) without truncation (valid from \(115/154\), count at most \(\beta\)). For \(L=4\), the balanced \(T=5\) works through \(\beta=5/4\) and \(T=6\) works from \(55/42\). For \(L=3\), \(T=5\) works through \(\beta=5/3\). In the highest part of that band, \(715/392\le\beta\le C/3\), use \([2(1,4,0)+3(3,1,0)]/11\) for \(x_0+x_1\le5/11+O(1/q+1/n)\); it is admissible from \(23/14\). The physical width of the earliest layer gives \(\beta x_2\le C-3\beta+O(1/n)\). Thus the total bound \(C-(28/11)\beta\le1\) applies there. The remaining subintervals of \(L=4,3\) are handled by these exact certificates with total coefficient 1 on each included variable:

| \(L\) | \(\beta\) range | Weighted rows | Largest required \(\beta\) | Sum of weights |
|---|---|---|---|---|
| 4 | \([5/4,55/42]\) | \([2(1,1,1,4)+3(1,2,2,0)+3(2,1,1,1)]/11\) | \(39/32\) | \(8/11\) |
| 3 | \([5/3,9/5]\) | \([(1,1,5)+4(2,2,1)]/9\) | \(23/14\) | \(5/9\) |
| 3 | \([9/5,715/392]\) | \([2(1,1,6)+5(1,4,0)+5(3,0,2)]/22\) | \(88/49\) | \(6/11\) |

The weight sum times the right endpoint is at most 1 in each line. Finally for \(\beta\ge C/2\) only a single nontrivial layer is present; four copies of it are admissible from \(\beta=18/7<C/2\), sufficient through \(\beta=4\). For \(\beta\ge4\), the single-target endpoint bound with four summands directly gives scaled count at most \(\max(5-\beta,C-5)+O(1/n)\le1+O(1/n)\).

## 2. The two-layer reduction

In the two-layer band \(C/3\le\beta\le C/2\), write \(x=x_0,y=x_1\). The combination \([2(1,4)+3(3,1)]/11\) works from \(\beta=C/3\) through \(11/5\); \([2(2,3)+(3,1)]/7\) works from \(115/56\) through \(7/3\). For the high part \(\beta\ge18/7\), use \(4x\le1+O(1/q+1/n)\) with the seven-term endpoint bound on the early set \(P=S\cap[a,E-a]\), giving scaled size at most \(20/7-\beta+O(1/n)\) for \(P\). The latter bound holds because \(C\le40/7\), and all nonzero residues of \(R_a(E-a)\) have representatives in \(P\). Thus \(\beta(x+y)\le20/7-3\beta/4+O(1/q+1/n)<1+O(1/q+1/n)\) here.

It remains to treat \(7/3\le\beta\le18/7\). Split the selected points into the early set \(P=S\cap[a,E-a]\) and the upper set \(U=S\cap(E-a,E]\). Write \(w=20|P|/n\) and let \(L_P\) be the scaled span of \(P\). The admissible row \(3x+y\le1+O(1/q+1/n)\) bounds the total by \(\beta/3+2w/3+O(1/q+1/n)\). If the required theorem fails with a sufficiently large absolute error constant, then
\[
 w>(3-\beta)/2,\qquad L_P\le C-2\beta . \tag{3}
\]
The strict lower bound can include an arbitrarily fixed absolute \(O(1/n)\) margin by choosing the overall error constant large. The set \(P\) contains \(a\), and its difference gcd \(g=\gcd(P-a)\) is at most 2, since \((C-2\beta)/3<(3-\beta)/2\) with a uniform margin. Normalize by subtracting \(a\) and dividing by \(g\). The [Lev exact repeated-sum interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) applies, with \(\kappa=\lfloor(\operatorname{span}-1)/(|P|-2)\rfloor\le2\) for \(g=1\), and \(\kappa\le1\) for \(g=2\) by (3). The normalized integer span and cardinality appear in this definition; the resulting statement in scaled units is that \(kP\) fills the congruence class \(ka\bmod g\) between \(k\beta+B\) and \(k(\beta+L_P)-B\) for the \(k\)'s used below, where
\[
 B=\kappa\big(2L_P-g(\kappa+1)w\big)+O(1/n),\qquad L_P\ge gw-O(1/n). \tag{4}
\]
For \(g=1,\kappa=1\) all uses have \(k\ge5\), for \(g=1,\kappa=2\) only \(k=7\), and for \(g=2,\kappa\le1\) all uses have \(k\ge3\). Thus we need no borderline case \(k=2\kappa\). A normalized full interval can be treated directly. In applying the following inequalities, rounded endpoints may shift by \(O(1/n)\) in scaled units; when these affect forbidden subintervals we remove \(O(1)\) integer boundary positions, and all contradictions at equal target endpoints use the margin in (3).

### 2.1. \(g=1\)

If \(\kappa=2\), seven summands fit 20: the left endpoint is at most \(2\beta+4C-9+O(1/n)<20\), by (3), and the right endpoint is at least \(7\beta+12w-O(1/n)>20\). So \(\kappa=1\). Write \(h=\beta+L_P\) and \(B=2L_P-2w+O(1/n)\). The seven-fold left endpoint is below 20 by (3); its right endpoint must then be below 20 too, so
\[
 7\beta+5L_P+2w\le20+O(1/n). \tag{5}
\]
The eight-fold right endpoint exceeds 20 by (3), so its left endpoint must exceed 20. Consequently \(8\beta+2L_P-2w\ge20-O(1/n)\), and substituting in (5) gives \(7w\le13\beta-30+O(1/n)\). If \(\beta<5/2\) this implies \(w\le5/14+O(1/n)\), and (3) also forces \(\beta\ge27/11-O(1/n)\), which is enough to use \(\beta>17/7\) for all large \(n\). If \(\beta\ge5/2\), the seven-term endpoint bound gives \(w\le20/7-\beta+O(1/n)\le5/14+O(1/n)\); again \(\beta>17/7\).

For an upper point \(b\) in scaled units, the six-fold interval for \(P\) forbids \(b\) in
\[
 [20-6h+B,\ 20-6\beta-B],
\]
and the five-fold interval forbids \(b\) in
\[
 [(20-5h+B)/2,\ (20-5\beta-B)/2].
\]
These follow respectively from \(6P+b\) and \(5P+2b\) not representing \(n\). The left endpoint of the second interval is at most \(C-\beta\), since \(5h-B+2(C-\beta)\ge \frac12\beta+\frac{15}{2}+2C-O(1/n)>20\). The second interval reaches the first, since \(12h-5\beta-3B\ge7\beta+12w-O(1/n)>20\). The first interval's right endpoint reaches \(10-C=61/14\): by (5) and (3),
\[
 20-6\beta-B\ge 12-(16/5)\beta+(14/5)w-O(1/n)
 \ge81/5-(23/5)\beta-O(1/n)\ge153/35-O(1/n)>61/14.
\]
Thus every upper point below \(61/14\) is forbidden, apart from \(O(1)\) potential rounding boundary points. On the remaining upper points apply the four-term endpoint bound at center 5: their scaled size is at most \(C-5=9/14\) up to \(O(1/n)\). Adding \(w\le5/14+O(1/n)\) contradicts failure of the target bound.

### 2.2. \(g=2\)

Here \(B=2L_P-4w+O(1/n)\le37/7-2\beta+O(1/n)\). If \(a\) is even, the seven-fold interval contains the even target 20 in scaled units: the left endpoint is at most \(5\beta+37/7+O(1/n)<20\), and the right is at least \(7\beta+14w-O(1/n)>20\). Suppose henceforth \(a\) is odd, so \(P\) consists of odd integers. The even congruence progression in \(6P\) rules out every even upper point \(b\) below \(61/14\). Indeed the relevant target \(20-b\) is in \([6\beta+B,6h-B]\) there: \(6\beta+B\le109/7+O(1/n)<20-61/14\) and \(6h-B\ge6\beta+12w-O(1/n)>18>20-C+\beta\). By dividing the surviving even upper points by 2 and using the four-term endpoint rule, their scaled size is at most \((C-5)/2+O(1/n)\).

For odd upper points \(b\), use three forbidden intervals, corresponding to \(3P+3b,\ 4P+2b,\ 5P+b\). Each sum has even total parity and the respective residual target lies in the congruence of the \(P\)-sum. In scaled units the forbidden intervals are
\[
 I_3=\left[(20-3h+B)/3,\ (20-3\beta-B)/3\right],\quad
 I_4=\left[(20-4h+B)/2,\ (20-4\beta-B)/2\right],\quad
 I_5=\left[20-5h+B,\ 20-5\beta-B\right].
\]
The right endpoints of \(3P,4P,5P\) are at least \(3\beta+6w,4\beta+8w,5\beta+10w\), respectively, up to \(O(1/n)\). Thus the three displayed forbidden intervals begin no later than \(11/3,4,5\), respectively. The end of \(I_3\) is at least 4 because \(3\beta+B\le55/7+O(1/n)<8\); the end of \(I_5\) is at least 7 because \(5\beta+B\le13+O(1/n)\). Any gap from the end of \(I_4\) to the beginning of \(I_5\) has length at most
\[
 \big(10-3\beta-2L_P-6w\big)_++O(1/n)
 \le(2\beta-5)_++O(1/n)
\]
by (3) and \(L_P\ge2w-O(1/n)\). Consequently the odd upper points with positions at least \(11/3\) cost at most \((2\beta-5)_+/2+O(1/n)\).

The lower odd upper points lie in \([C-\beta,11/3]\) up to endpoint rounding. After translating by 1 and dividing by 2 in integer units, use the six-term endpoint bound with transformed target \((n-6)/2\). Its center is the image of \(n/6\), scaled \(10/3\) before the transformation. Since \(C-\beta\ge43/14\), both distances to that center are at most \(1/3\) before division by 2. The lower odd upper points therefore cost at most \(1/6+O(1/n)\). Finally \(w\le(C-2\beta)/2+O(1/n)\) because \(P\) lies in one parity. The entire scaled count is bounded by
\[
 (C-2\beta)/2+(C-5)/2+1/6+(2\beta-5)_+/2+O(1/n)<1+O(1/n).
\]
For \(\beta\le5/2\) the main term is largest at \(7/3\), giving \(41/42<1\); for \(\beta\ge5/2\) it is \(17/21<1\). This excludes the final case and proves (1).
