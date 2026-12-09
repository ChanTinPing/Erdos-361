# The 59/140 cap: below 5/4 in the low-only residual three-layer boxes

At the second central crossing \(c=59/140\), consider the three-layer semigroup branch in units \(n/10\), so the target is 10, the cap is \(C=59/14\), and the multiplicity is \(\beta=10a/n\). This note closes the whole following **scoped** branch:
\[
 17/14\le\beta\le5/4,\qquad \mu=\max(S\cap[a,E-2a])/(n/10)\le61/42.
\]
These bounds on the earliest maximum cover the low-\(\beta\) residual boxes of the middle three-layer replay. The other middle boxes, and upper \(\beta\), are handled by the complementary certificate/analysis. Work in limiting real units on any deep-divisibility sequence with fixed excess over normalized count 1; bounded \(o(1)\) errors are handled as before.

## 1. Five-vertex parameter region

Let \(P=S\cap[a,E-2a]\) with actual maximum \(\mu=\beta+L\), scaled size \(w\), and hole length \(\Delta_P=L-w\), the latter up to \(o(1)\). The virtual \(2x+y\) and ordinary \(x+2y\) rows give first-two-layer budget \(37/42+o(1)\); thus \(w>5/42\). The variable-modulus gap \([D,3]\), \(D=135/28-3\beta/2\), implies \(P\subset[\beta,D/2]\cup[3/2,C-2\beta]\). Since \(\mu<3/2\), only the first term can contribute. Moreover \(L\le61/42-17/14=5/21<2w\), so the difference gcd of \(P\) and its normalized Lev parameter are both one (complete intervals are immediate).

By the [Lev interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2), \(7P\) begins below 10 and \(8P\) ends above 10. Avoidance thus forces \(7\beta+5L+2w\le10\) and \(8\beta+2\Delta_P\ge10\) in the limit. In particular the centered lower endpoint \(p^-=\beta+\Delta_P/2\) is \(\ge5/4\). Intersect the seven affine constraints
\[
 17/14\le\beta\le5/4,\quad w\ge5/42,\quad L\ge w,\quad
 \beta+L\le61/42,\quad L\le135/56-7\beta/4,\quad
 7\beta+5L+2w\le10,\quad8\beta+2L-2w\ge10.
\]
(Here the two \(\beta\) endpoints count as a single displayed range.) Intersections of triples give the five vertices
\[
 (11/9,5/42,29/126),\ (59/48,47/336,25/112),\
 (5/4,5/42,5/42),\ (5/4,5/42,17/84),\
 (5/4,5/28,5/28).
\]

## 2. Three bands and the small high gap

For an extra selected point \(b\), \(jP+kb\) excludes \(b\) from
\[
 I(j,k)=[(10-j\mu+2\Delta_P)/k,\ (10-j\beta-2\Delta_P)/k].
\]
The chain \(I(5,2),I(6,1),I(4,2)\) starts below \(C-2\beta\) by at least \(23/168\); the respective forward/reverse overlaps are \(5/56,37/42\) and \(13/84,5/7\). Thus after \(P\) one need only count a middle set \(M\subset[r(4,2),D]\), followed by the forbidden band \([D,3]\). The interval \(I(3,2)\) starts below 3 by at least \(3/56\) and ends above 3 by at least \(1/24\). It may leave a gap \(T=(r(3,2),l(5,1))\) before \(I(5,1)\); the reverse overlap margin is at least \(19/28\), so the remaining high set \(H\) starts at \(R=r(5,1)\).

The selected points in \(H\) and in the optional \(T\) have **combined** scaled count at most \(C-5+\beta+o(1)\). Indeed, \(2H\) omits the shifted target \(n-2a\), and reflection about \(5-\beta\) in the physical interval \([R,C]\) gives this as the basic upper for \(H\), since \(R\le5-\beta\) and \(C\ge3\beta+2\Delta_P\). Every selected \(t\in T\) also excludes the exact reflected point \(10-2\mu-t\) from \(H\) (two copies of the actual maximum of \(P\) may be used). These reflected points are distinct and all lie in the **unmatched high portion** \([3\beta+2\Delta_P,C]\) of the \(H\) pairing: their minimum is \(\ge3\mu-2\Delta_P\ge3\beta+2\Delta_P\) since \(3w-\Delta_P\ge31/126\), and maximum is \(\le 5-\beta/2-L-w\le C-13/168\). Therefore each point of \(T\) pays for its own separate high omission, without charging any existing matched pair.

Write \(m\) for the scaled size of \(M\). Failure implies \(m>m_0=6-C-\beta-w\ge5/14\). Its hole length satisfies \(\Delta_M\le D-r(4,2)-m_0=:U_M\le19/168\), so \(M\) also has difference gcd and Lev parameter one. The quoted numerical bounds are affine evaluations on the five vertices above. The four-fold interval of \(M\) contains its centered interval repeated four times, with right endpoint \(>10\) (the estimate \(4(r(4,2)+m_0)\ge34/3\) suffices). Thus its centered lower endpoint \(m^-\ge5/2\).

## 3. Centered upper endpoints

For \(P+3M\), the Lev interval of \(3M\) is longer than the largest gap in \(P\); adding all translates gives a single consecutive interval. In centered upper endpoints \(p^+,m^+\) its right endpoint is at least \(p^++3m^++(\Delta_P-\Delta_M)/2-o(1)\). Likewise \(5P+M\) has right endpoint at least \(5p^++m^++(\Delta_P+\Delta_M)/2-o(1)\). Both left endpoints are below 10 with fixed margin: \(p^-\le4/3,\ m^-\le145/56\), and the additional left margin, where positive, is \(<1/8\).

If \(\Delta_M\le3\Delta_P\), weight these two upper constraints by \(2/7,1/7\), respectively; the combined right margin \((3\Delta_P-\Delta_M)/14\) is nonnegative. Hence \(p^++m^+\le30/7+o(1)\).

Otherwise restrict the parameter region to \(3\Delta_P\le U_M\). Its six vertices, by the same triple-intersection calculation, are
\[
 (395/318,365/2226,145/742),\quad(995/798,5/42,5/38),\quad
 (5/4,5/42,5/42),\quad(5/4,5/42,15/112),\quad
 (5/4,165/1064,25/133),\quad(5/4,5/28,5/28).
\]
On this region \(2(w-\Delta_P)-U_M\ge155/1064\). Hence the elementary consecutive interval in \(2P\), of length \(2(w-\Delta_P)+o(1)\) by pair matching, is longer than the largest gap of \(M\); it is also longer than that of \(P\) since \(\Delta_M>3\Delta_P\). Adding \(P,M,M\) successively gives \(3P+2M\) with right endpoint at least \(3p^++2m^++\Delta_M-\Delta_P/2-o(1)\); again the left endpoint is below 10 by the same centered lower-endpoint check. Combine \(P+3M\) and \(3P+2M\) with weights \(1/7,2/7\). The resulting right margin \((3\Delta_M-\Delta_P)/14>0\), so again \(p^++m^+\le30/7+o(1)\).

We conclude
\[
 |P\cup M\cup T\cup H|/(n/10)
 \le30/7-5/4-5/2+C-5+\beta+o(1)
 =1+\beta-5/4+o(1)\le1+o(1).
\]
This rules out the scoped low-only residual branch for \(\beta\le5/4\).
