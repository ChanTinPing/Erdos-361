# The real-cap lower-limit formula extends through \(1/4\)

Let \(F(n,E)\) be the maximum size of a subset of \([1,E]\) with no distinct subset sum equal to \(n\), as in JSP-000299 / Erdős #361. For \(1/5\le c\le1/4\),
\[
\begin{aligned}
 \liminf_n F(n,\lfloor cn\rfloor)/n &=\max(1/30,c-1/5),\\
 \liminf_n F(n,\lfloor(1-c)n\rfloor)/n &=\max(1/30,c-1/5)+1/2-c.
\end{aligned}
\tag{1}
\]
These are limits along every sequence with \(\operatorname{snd}(n)\to\infty\). Together with the proof through \(1/5\) and its predecessors, this gives the lower limits on \(0<c\le1/4\) and \(3/4\le c<1\). It does not give all subsequential limits at these caps. No Lean verification is claimed.

## 1. Common rules and the outer bands

For a numerical semigroup \(S\) with Frobenius number \(n\), let \(K(E)=|S\cap[1,E]|\), \(a=\min(S\setminus\{0\})\), and \(q=\operatorname{snd}(n)\). It suffices to prove \(K(E)\le n/30+O(n/q+1)\) at the crossing \(c_0=7/30,\ E=\lfloor c_0n\rfloor\): the same monotonicity and cap Lipschitz argument as in the previous proof gives the upper throughout \(1/5\le c\le1/4\), and the avoiding intervals \((n/6,n/5)\) and \((n/5,n/4)\), cut at \(E\), give the matching lower throughout. As in the earlier uniform distinct-sum transfer and reflection, the semigroup estimates then imply (1). Odd \(n\) has \(q=2\), so its entire upper estimate is absorbed by the permitted error; in the proof below we may assume that \(n\) is even.

We measure positions and cardinalities in units of \(n/30\) below, and write \(\beta=30a/n\). Thus the cap is at most 7 and the target is 30 in these units. If \(R_b(h)\) is the sublevel set of Apéry minima modulo any positive \(b\in S\), we use the enlarged-window Kneser rule: \(T\) nonnegative integer thresholds with total strictly below \(n+b\) give \(\sum|R_b(h_i)|\le b+(T-2)b/q\). The target residue and hence its whole stabilizer coset are missing (pad witnesses by copies of \(b\)); the index of that stabilizer is a divisor of \(b\) not dividing \(n\), hence at least \(q\). Throughout this proof every row has bounded arity. If an upper threshold has been expressed in \(n/30\) units, take its integer floor and decrease by one to make the total strict, retaining residue 0 and changing each included component by at most one.

Write \(x_i=|R_a(E-i a)|/a\). The sum of the unnormalized layer sizes is \(K(E)+1\). For a band \(7/(L+1)\le \beta\le 7/L\) bounded away from zero, all but \(L\) layers contribute at most \(O(1)\) points in total. Hence the scaled count is at most \(\beta\sum_{i<L}x_i+O(1/n)\). An admissible row \((u_0,\ldots,u_{L-1})\) means \(\sum u_i x_i\le1+O(1/q+1/n)\); it follows by the preceding rule if the given thresholds for the layers, counted with these multiplicities, total at most \(30+\beta\) in scaled units.

Here are the outer ranges:
- For \(a/n\) below a sufficiently small fixed positive \(\eta\), the continuous Apéry argument with eight thresholds paired by reflection on \([0,c_0]\) gives \(K(E)/n\le c_0/8+3a/(8n)+O(1/q+1/n)\). As \(c_0/8=7/240<1/30\), this suffices. Thereafter \(L\) stays bounded.
- For \(L\ge5\), use the two budgets at the crossing as in the earlier truncated-layer proof. In scaled units they give
\[
 \frac{30K(E)}{n}\le\frac{\beta L}{T}
     +\left(7-\frac{30+(J+1)\beta}{T}\right)_+
     +O(1/q+1/n),\qquad J=\lfloor T(L-1)/2\rfloor.
\tag{2}
\]
This follows by truncating the cap at \(\min(E,\lfloor(n+(J+1)a-1)/T\rfloor)\) and averaging balanced tuples of layers, then paying for the lost positions. The thresholds stay nonnegative because \((a/n)(T(L-1)-(J+1))\le c_0T/2<1\). For \(\beta\le6/L\) take \(T=6\), when \(J+1-L=2L-2\ge L+1\). The untruncated main term is at most 1; the truncated main term is at most \(7-(30+7)/6<1\). This lower-budget branch also applies to \(L=3,4\). For \(\beta\ge6/L\) and \(L\ge5\), take \(T=7\) and \(J+1-L\ge2L\). The untruncated main term is at most 1 and the truncated one is at most \(7-(30+12)/7=1\).
- For \(\beta\ge7/2\), the usual truncated single layer applies up to \(\beta=5\): \(K(E)/n\le\max((a/n)/5,c_0-1/5)+O(1/q+1/n)\). Indeed truncate at \(\lfloor(n+a-1)/5\rfloor\), apply Kneser to five copies, count at most one repeated residue endpoint because the cap is \(\le 2a\), and add back the truncated positions. Above \(\beta=5\) the single-target repeated-sum endpoint bound with five summands bounds the scaled count by \(\max(6-\beta,7-6)+O(1/n)\le1+O(1/n)\).

## 2. Four layers

Only \(3/2\le\beta\le7/4\) remains for \(L=4\). The row threshold is \(\beta\ge[7\sum u_i-30]/(1+\sum i u_i)\). The following weighted rows each have total coefficient 1 on every \(x_i\). Their weight sum times the indicated upper endpoint is at most 1.

| Range | Weighted rows | Largest required \(\beta\) | Weight sum |
|---|---|---|---|
| \([3/2,63/38]\) | \(5(0,1,4,4)/42+(1,1,1,6)/126+55(1,4,0,1)/252+65(3,0,2,1)/252\) | \(3/2\) | \(38/63\) |
| \([63/38,17/10]\) | \(4(1,3,2,0)/17+7(2,1,1,4)/34+3(2,1,3,0)/34+(3,0,1,3)/17\) | \(13/8\) | \(10/17\) |
| \([17/10,7/4]\) | \(55(0,1,4,6)/357+9(0,2,5,1)/119+2(0,5,1,0)/357+(3,2,0,0)/3\) | \(47/28\) | \(29/51\) |

## 3. A forced gap and three layers

Suppose the required upper bound fails with a sufficiently large absolute error constant. The adjustable-modulus argument gives a **gap**: \(S\) has no positive point in \([D,5]\) in scaled units, where
\[
 D=(30-5\beta)/4. \tag{3}
\]
Indeed a positive \(b\in S\) in this interval permits cutoff \(E'=\min(E,\lfloor(n+b-1)/5\rfloor)\). The lower bound on \(b\) gives \(E'<a+b\); all positive points in the cutoff are therefore injective modulo \(b\). Five-copy Kneser gives \(K(E)\le b/5+(E-(n+b)/5)_++O(n/q+1)\le n/30+O(n/q+1)\), a contradiction. This uses \(b\nmid n\), automatic from multiples of any \(b\in S\) and \(n\notin S\), and the error is uniform in the chosen \(b\).

For \(L=3\) only \(2\le\beta\le7/3\) remains. If \(\beta\ge30/13\), the scaled \(b=2\beta\) is in the gap, impossible. Otherwise write \(x=x_0,y=x_1,z=x_2\). The three threshold bounds can be taken as \(7,D,7-2\beta\): the old middle threshold \(7-\beta\) lies in \([D,5]\) for \(\beta\ge2\). Up through \(\beta=208/97\) the following certificates give total coefficient 1 on each variable:

| Range | Weighted rows | Largest required \(\beta\) | Weight sum |
|---|---|---|---|
| \([2,32/15]\) | \(3(1,2,5)/32+7(1,5,0)/64+17(3,1,2)/64\) | \(2\) | \(15/32\) |
| \([32/15,208/97]\) | \(2(0,6,1)/39+3(2,3,1)/13+7(3,0,4)/39\) | \(19/9\) | \(6/13\) |

In the rest of the band, \((1,5,0)/13+4(3,2,0)/13\) gives \(x+y\le5/13+O(1/q+1/n)\); those two rows are admissible from \(\beta=2\). Put \(P_2=S\cap[a,E-2a]\). Each nonzero residue in the third layer has a representative in \(P_2\), so \(\beta z\le 30|P_2|/n+O(1/n)\). For any \(p\in P_2\), interpreted in scaled units, neither \(p+\beta\) nor \(2p\) can lie in the gap. In particular \(p+\beta\le 7-\beta\le5\), so \(p<D-\beta\); doubling the point shows
\[
 P_2\subseteq[\beta,D/2]\ \cup\ [5/2,D-\beta]
 \quad\text{in scaled units}. \tag{4}
\]
Points exactly on a forbidden endpoint are absent; closed intervals here are harmless upper bounds.

If the high interval in (4) contains no points of \(P_2\), thirteen terms of \(P_2\) cannot sum to \(n\) even with repetition. The one-target endpoint bound gives \(30|P_2|/n\le30/13-\beta+O(1/n)\), since \(D/2-30/13\le30/13-\beta\) for \(\beta\le30/13\). Then \(5\beta/13+30/13-\beta\le1\) for \(\beta\ge17/8\), in particular in the present range.

If that high interval is occupied, let \(h,H\) be its least and greatest selected points, in scaled units. Low points must avoid \([D-h,5-h]\) and \([D-H,5-H]\), since adding \(h\) or \(H\) otherwise hits the gap. The forbidden intervals overlap, because \(H-h\le D-\beta-5/2\le 5-D\) for \(\beta\ge15/7\), and \(208/97>15/7\). Consequently the high portion costs at most \(H-h\), the low part below the merged forbidden interval at most \(D-H-\beta\) (nonnegative because \(H+\beta<D\)), and the low part above it at most \((D/2+h-5)_+\), all up to integer endpoint errors. Summing,
\[
 30|P_2|/n
 \le \max(D-\beta-h,3D/2-\beta-5)+O(1/n)
 \le D-\beta-5/2+O(1/n).
\]
The last inequality uses \(h\ge5/2\) and \(D\le5\). The total scaled count is at most \(5\beta/13+D-\beta-5/2+O(1/q+1/n)\), at most \(1+O(1/q+1/n)\) when \(\beta\ge208/97\). This proves the three-layer part.

## 4. Two layers

For \(7/3\le\beta\le7/2\), \((x,y)=(x_0,x_1)\), and the gap again allows thresholds \(7,D\). If \(\beta\ge10/3\), the modulus \(b=a\) is in the gap, contradiction. Below this only \(P=S\cap[a,E-a]\) lies below the gap and all other points of \(S\cap[1,E]\) are above 5 in scaled units. Also \(P\subseteq[\beta,D]\) and \(\beta y\le30|P|/n+O(1/n)\).

The lower two-layer range up through \(\beta=3\) has the following short certificates, each with coefficients \(1,1\) and a weight sum times the upper endpoint at most 1. The first line uses the larger original bounds \(7,7-\beta\), the remaining lines use \(7,D\).

| Range | Weighted rows | Largest required \(\beta\) | Weight sum |
|---|---|---|---|
| \([7/3,5/2]\) | \((2,3)/5+(3,2)/5\) | \(5/3\) | \(2/5\) |
| \([5/2,14/5]\) | \(3(2,4)/14+(4,1)/7\) | \(22/9\) | \(5/14\) |
| \([14/5,23/8]\) | \(3(1,6)/23+5(4,1)/23\) | \(44/17\) | \(8/23\) |
| \([23/8,3]\) | \((3,3)/3\) | \(54/19\) | \(1/3\) |

For \(34/11\le\beta<10/3\), use \((4,1)\) and the nine-summand endpoint bound on \(P\). The larger distance from \(10/3\) to the endpoints of \([\beta,D]\) is \(D-10/3=(5/4)(10/3-\beta)\). Thus the scaled count is at most
\[
 \frac{\beta}{4}+\frac{3}{4}\frac54(10/3-\beta)+O(1/q+1/n)
 =\frac{25}{8}-\frac{11\beta}{16}+O(1/q+1/n)\le1+O(1/q+1/n).
\tag{5}
\]

It remains to treat \(3\le\beta\le34/11\). Put \(w=30|P|/n\) and write \(L_P\) for the span of \(P\) in scaled units. Since the \((4,1)\) row yields an upper bound of \(\beta/4+3w/4+O(1/q+1/n)\), failure of the required estimate forces
\[
 w>(4-\beta)/3,\qquad L_P\le D-\beta\le3/4.
\tag{6}
\]
We may in addition retain any fixed absolute \(O(1/n)\) margin in the strict lower bound for \(w\) by choosing the original error constant sufficiently large. The set \(P\) contains \(a\). Its difference gcd \(g=\gcd(P-a)\) is at most 2: otherwise its cardinality is at most \(L_P(n/30)/3+1\), contrary to (6) for large \(n\). Normalize by subtracting \(a\) and dividing by \(g\).

Apply [Lev's exact interval theorem for repeated sumsets, Theorem 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) to this normalized set. The corresponding \(\kappa=\lfloor(\operatorname{span}-1)/(|P|-2)\rfloor\) is at most two for \(g=1\), and at most one for \(g=2\), with room by (6). For the relevant \(k=7,9\) this theorem fills every integer of congruence \(ka\bmod g\) between the endpoints \(k\beta+B\) and \(k(\beta+L_P)-B\) in scaled units, where
\[
 B=\kappa\bigl(2L_P-g(\kappa+1)w\bigr)+O(1/n).
\]
An integer interval set can alternatively be handled directly. The floor errors in all bounds that follow are absorbed by the margin in (6).

* If \(g=1\), use \(k=9\). The left endpoint is at most \(9\beta+\max(2L_P-2w,4L_P-6w)+O(1/n)<30\), with room by \(\beta\le34/11,L_P\le3/4,w>(4-\beta)/3\). The right endpoint is at least \(\min(9\beta+9w,9\beta+11w)-O(1/n)\): use \(L_P\ge w-O(1/n)\). By (6) and \(\beta\ge3\) this reaches 30. Thus \(n\in9P\), impossible.
* If \(g=2\) and \(a\) is even, again use \(k=9\). Now \(B=2L_P-4w+O(1/n)\), the left endpoint is below 30 and the right is at least \(9\beta+18w-O(1/n)>30\) since \(L_P\ge2w-O(1/n)\). As \(n\) is even, it lies in the required congruence class, a contradiction.
* If \(g=2\) and \(a\) is odd, use \(k=7\) with the same margin \(B\). The left endpoint is below 23 and the right is at least \(7\beta+14w-O(1/n)>25\). Hence every odd integer with scaled value in \([23,25]\) belongs to \(7P\). Any odd selected upper point \(b\) in \([5,7]\) would then give \(n-b\in7P\), impossible. All upper points are even. Divide them by 2 and apply the five-summand endpoint bound to that upper set with target \(n/2\), obtaining an upper cardinality at most \((1/2)(n/30)+O(1)\), since the enclosing span from the scaled one-fifth center 6 is at most 1 in each direction before division by 2. Meanwhile \(P\) lies in one parity class and has scaled cardinality at most \(L_P/2+O(1/n)\le3/8+O(1/n)\). The total is then at most \((7/8)(n/30)+O(1)\), impossible under the assumed failure.

All two-layer cases are closed. Together with the previous sections this proves the semigroup estimate at \(c_0\) and hence (1).
