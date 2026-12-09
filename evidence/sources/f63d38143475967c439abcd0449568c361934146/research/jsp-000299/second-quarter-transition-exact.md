# Exact second transition above the quarter cap

Write \(f_c(n)=F(n,\lfloor cn\rfloor)\) for the original distinct-subset extremum in JSP-000299 / Erdős #361. We prove
\[
 \liminf_n f_c(n)/n=
 \begin{cases}
 3/56,&2/7\le c\le921/3080,\\
 c-27/110,&921/3080\le c\le3/10 .
 \end{cases} \tag{1}
\]
These are also limits along **every** sequence with \(\operatorname{snd}(n)\to\infty\). Reflection adds \(1/2-c\) at the complementary cap \(1-c\). Together with the earlier bands through \(2/7\), this gives the original liminf for all \(0<c\le3/10\) and \(7/10\le c<1\). It is not a determination of other cluster values, or of the limits along every fixed least-nondivisor class at interior caps. No Lean verification is claimed.

It suffices to prove the upper at \(c_*=921/3080\): monotonicity handles the flat part, and cap Lipschitzness the rising part. The two- and three-band constructions attain the matching lower bounds. The uniform distinct-sum transfer and reflection then give (1) from the semigroup bound below.

## 1. Normalization and outer layers

For a numerical semigroup \(S\) of Frobenius number \(n\), put \(q=\operatorname{snd}(n)\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor c_*n\rfloor\), \(K=|S\cap[1,E]|\). We show \(K\le(3/56)n+O(n/q+1)\). We may assume \(6\mid n\), since otherwise \(q\le3\) and the error absorbs the count. Scale all positions and cardinalities in units of \(3n/56\); then the target and the limiting cap, respectively, are
\[
 N=56/3,\qquad C=307/55,\qquad \beta=56a/(3n).
\]
The integer cap in scaled units is \(C+O(1/n)\), at most \(C\). In the rest of the proof bounded \(O(1/n)\) endpoint errors are implicit in geometric counts, and every Kneser bound has normalized error \(O(1/q+1/n)\). A contradiction argument assumes the desired upper fails with a sufficiently large absolute constant, so strict lower bounds deduced from it can retain any fixed absolute \(O(1/n)\) margin.

In \(C/(L+1)\le\beta\le C/L\), write \(x_i=|R_a(E-ia)|/a\) for Apéry sublevels. For \(\beta\) bounded below the scaled count is \(\beta\sum_{i<L}x_i+O(1/n)\). A row \(\mathbf u\) on these layers with coefficient sum \(T\) and weighted index sum \(J=\sum_i i u_i\) gives \(\mathbf u\cdot\mathbf x\le1+O(1/q+1/n)\) from \(\beta\ge (TC-N)/(J+1)\). This is the enlarged-window Kneser rule; to make a threshold strict, decrease each integer cutoff by one, preserving residue zero. The same rule works with any modulus \(b\in S\setminus\{0\}\), as the stabilizer must have index dividing \(b\) but not dividing \(n\). As in the balanced truncated argument, for \(J=\lfloor T(L-1)/2\rfloor\) we also have
\[
 K/((3/56)n)\le\frac{\beta L}{T}+
     \left(C-\frac{N+(J+1)\beta}{T}\right)_++O(1/q+1/n). \tag{2}
\]
Indeed truncate the cap to \(\lfloor(n+(J+1)a-1)/T\rfloor\) if needed and apply the balanced tuple before adding back at most one selected point per available position. Here the \(T=5,6\) truncations keep all the included thresholds nonnegative for large \(n\), as \(Tc_*/2<1\).

The continuous Apéry average with six thresholds handles a fixed small interval near \(\beta=0\), since \(C/6<1\). For \(L\ge9\), (2) with \(T=6\) is always sufficient: when clipped the main term is \(C-N/6-(L-1)\beta/3\le (2C/3)(1+1/(L+1))-N/6<1\), and otherwise it is at most \(C/6\). The \(T=5\) bound also suffices for \(L\ge4\) when \(\beta\le5/L\): its clipped main term is at most \(C-N/5-(4/5)(C/5)<1\), using \((J+1-L)/(L+1)\ge4/5\). For \(L=5,6,7,8\), \(T=6\) applies above the last endpoint in the corresponding table entries below (the threshold is \((3C-N/2-3)/(L-1)\)). Thus the following exact row table covers the remaining \(L=3,\ldots,8\) outer ranges. A display \([c_1\mathbf u_1+\cdots]/d\) lists weights \(c_i/d\). Every layer has coefficient 1, all row thresholds are at most the left endpoint, and the weight sum times the right endpoint is at most 1.

| \(L\) | Range | Weighted rows |
|---|---|---|
| 8 | \([5/8,104/165]\) | \([142(1,1,1,0,1,0,0,1)+22(1,1,1,0,0,1,1,0)+22(1,1,1,0,0,0,1,2)+44(0,0,0,3,1,2,0,0)+27(0,0,0,2,0,1,5,0)+7(0,0,0,0,0,7,1,0)]/186\) |
| 7 | \([5/7,364/495]\) | \([3(1,1,1,1,0,0,1)+(1,0,1,1,1,1,1)+(0,1,0,0,3,3,0)]/4\) |
| 6 | \([5/6,728/825]\) | \([6(3,0,0,0,1,0)+2(2,0,1,0,0,3)+11(0,2,0,2,1,1)+5(0,0,4,0,1,1)]/22\) |
| 5 | \([1,38/35]\) | \([49(3,0,0,1,0)+94(1,3,0,0,0)+22(0,1,2,3,0)+52(0,0,5,0,1)+63(1,0,0,3,4)]/304\) |
| 5 | \([38/35,182/165]\) | \([38(1,3,0,0,0)+41(2,0,2,0,1)+125(1,1,1,2,1)+5(2,0,0,1,5)+16(0,1,3,0,4)]/255\) |
| 4 | \([5/4,4/3]\) | \([(2,2,0,0)+(2,0,1,3)+(0,2,3,1)]/4\) |
| 4 | \([4/3,25/18]\) | \([9(2,1,1,1)+7(1,2,2,0)+2(0,1,1,8)]/25\) |
| 4 | \([25/18,307/220]\) | \([39(2,2,0,0)+9(3,0,0,2)+17(0,1,5,1)+10(0,1,2,7)]/105\) |
| 3 | \([307/220,14/9]\) | \([3(2,2,0)+4(2,0,3)+2(0,4,1)]/14\) |
| 3 | \([14/9,5/3]\) | \([2(2,1,2)+(1,3,1)]/5\) |

In the one-layer range \(C/2\le\beta\le4\), truncate at \(\lfloor(n+a-1)/4\rfloor\); residue injectivity up to \(E\le2a\), apart from the possible repeated zero-residue endpoint, gives scaled upper \(\max(\beta/4,C-N/4)+O(1/q+1/n)\le1+O(1/q+1/n)\). For \(\beta\ge4\) the one-target endpoint bound with four summands suffices, since \(\max(N/4-\beta,C-N/4)<1\) when the set is nonempty.

## 2. The adjustable modulus and two layers

A failure of the target bound forces absence of \(S\) points in the interval
\[
 [D,4],\qquad D=(N-4\beta)/3. \tag{3}
\]
Indeed any scaled point there can serve as the modulus \(b\in S\). The cap truncated at \(\lfloor(n+b-1)/4\rfloor\) is below \(a+b\), so its positive selected points are injective modulo \(b\), giving scaled count at most \(\max((b/(3n/56))/4,C-N/4)+O(1/q+1/n)\le1+O(1/q+1/n)\). This is exactly the variable-modulus argument, including the floor and the required strict threshold.

For \(L=2\) let \(P=S\cap[a,E-a]\), \(U=S\cap(E-a,E]\), and let \(w,L_P\) be the scaled size and span of \(P\). The combination \([2(1,4)+3(3,1)]/11\) works from \(\beta=C/3\) up through \(11/5\). The row \(3x_0+x_1\) is admissible throughout; hence failure forces \(w>(3-\beta)/2\). For \(\beta\ge8/3\) the point \(a\) itself in (3) gives an immediate contradiction. For \(37/15\le\beta<8/3\), the gap and \(C-\beta<4\) give \(P\subset[\beta,D]\) in scaled units. The seven-term endpoint bound gives \(w\le(4/3)(8/3-\beta)+O(1/n)\), and the scaled total is at most \(\beta/3+2w/3+O(1/q+1/n)\le64/27-5\beta/9+O(1/q+1/n)\le1+O(1/q+1/n)\).

It remains that \(11/5\le\beta\le37/15\). Again \(P\subset[\beta,D]\) and \(U\subset(4,C]\) up to \(O(1)\) rounding boundary points, since \(D<C-\beta<4\) throughout. The difference gcd \(g\) of \(P\) is at most 2 by \(L_P\le C-2\beta<3(3-\beta)/2\); after normalization by subtracting \(a\) and dividing by \(g\), Lev's exact repeated-sum theorem has \(\kappa\le2\) for \(g=1\) and \(\kappa\le1\) for \(g=2\). With \(h=\beta+L_P\) its interval runs from \(j\beta+B\) to \(jh-B\) in class \(ja\bmod g\), where \(B=\kappa(2L_P-g(\kappa+1)w)+O(1/n)\). We use [Lev, Theorem 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2).

* If \(g=1,\kappa=2\), the seven-term left endpoint is at most \(6\beta+4D-9+O(1/n)<N\), while the right is at least \(7\beta+12w-O(1/n)>N\). If \(g=1,\kappa=1\), the seven-term left endpoint is still below \(N\), and for \(\beta\ge7/3\) the right reaches \(N\) since it is at least \(7\beta+7w-O(1/n)\). For \(\beta\le7/3\), the eight-term right endpoint is above \(N\). To miss \(N\) in both seven and eight terms requires \(7\beta+5L_P+2w\le N+O(1/n)\) and \(8\beta+2L_P-2w\ge N-O(1/n)\), implying \(7w\le13\beta-3N/2+O(1/n)\). This contradicts the strict bound \(w>(3-\beta)/2\) throughout \(\beta\le7/3\) with the chosen boundary margin.
* If \(g=2\) and \(a\) is even, the seven-term even progression hits \(N\): its left is at most \(7\beta+2D-6+O(1/n)<N\) and its right at least \(7\beta+14w-O(1/n)>N\). If \(a\) is odd and \(\beta\le9/4\), the eight-term even progression hits \(N\): its left is at most \(8\beta+2D-6+O(1/n)<N\) and its right at least \(8\beta+16w-O(1/n)>N\).
* For \(g=2,\ a\) odd, \(\beta\ge9/4\), every odd \(b\in U\) would give a representation by \(5P+b\). The five-term odd interval starts at most \(5\beta+2D-6+O(1/n)<N-C\) and ends at least \(5\beta+10w-O(1/n)>15>N-4\). Thus \(U\) is even, and its scaled size is at most \((C-N/4)/2+O(1/n)\) by applying the four-term endpoint bound after division by 2. Also \(P\) has scaled size at most \((D-\beta)/2+O(1/n)\). The sum of these upper bounds is strictly less than 1 already at \(\beta=9/4\) and decreases thereafter.

## 3. Three layers before the three-band rigidity step

The table handled \(\beta\le5/3\), so suppose \(5/3\le\beta\le C/3\). Let \(P=S\cap[a,E-2a]\) now be the earliest layer, with scaled size \(w\) and span \(L_P\). Because \((2,2,0)\) is admissible throughout, failure implies \(w>1-\beta/2\). For \(\beta\ge58/33\), use the gap (3): since \(p+\beta\le C-\beta<4\) for \(p\in P\), one has \(p\le D-\beta\), and doubling shows \(P\subset[\beta,D/2]\cup[2,D-\beta]\). If no high points occur, the ten-term endpoint bound gives \(w\le N/10-\beta+O(1/n)\) and \(\beta/2+w\le1+O(1/n)\) for \(\beta\ge26/15\). If high points occur, let their minimum and maximum be \(h,H\). The low points must miss \([D-h,4-h]\cup[D-H,4-H]=[D-H,4-h]\), since \(H-h\le D-\beta-2\le4-D\) when \(\beta\ge58/33\). Adding the remaining low lengths and the high span gives \(w\le\max(D-\beta-h,3D/2-\beta-4)+O(1/n)\le D-\beta-2+O(1/n)\). Then \(\beta/2+w\le1+O(1/n)\) exactly from \(\beta=58/33\) onward. This is the same closure/doubling argument as in the quarter-cap proof.

We are left with \(5/3\le\beta\le58/33\), \(L_P\le C-3\beta\) and \(w>1-\beta/2\). Then \(g=\gcd(P-a)\le3\), and \(\kappa\le3\) for \(g=1\), \(\kappa\le1\) otherwise. If \(g=2\), use \(10P\); it includes the even target because \(10\beta+B\le6\beta+2C-4+O(1/n)<N\), \(10h-B\ge10\beta+20w-O(1/n)>N\). If \(g=3\), use \(9P\); its residue is zero modulo 3, the left is at most \(6\beta+2C-6+O(1/n)<N\), and the right at least \(9\beta+27w-O(1/n)>N\). If \(g=1\) and \(\kappa=2\) or 3, use \(10P\): the left is at most \(4C-6+\beta\) or \(6C-12-2\beta\) (plus \(O(1/n)\)), both \(<N\). Its right is at least \(10\beta+12w\) or \(10\beta+16w\), up to \(O(1/n)\); the threshold is \(N\) or larger by the failure assumption \(w>1-\beta/2\), with the boundary margin retained. All are impossible.

## 4. Rigidity of the remaining three bands

The remaining \(P\) has gcd 1 and \(\kappa=1\). Write \(h=\beta+L_P\), \(B=2(L_P-w)\) (up to \(O(1/n)\)). The left endpoint of \(10P\) is at most \(5\beta+2C-2+O(1/n)<N\) by \(L_P\le C-3\beta\) and \(w>1-\beta/2\); the right endpoint of \(11P\) is at least \(11\beta+11w-O(1/n)>N\). To miss \(N\) therefore requires
\[
 10\beta+8L_P+2w\le N+O(1/n),\qquad
 11\beta+2L_P-2w\ge N-O(1/n). \tag{4}
\]
With \(w>1-\beta/2\), \(L_P\ge w-O(1/n)\), this gives \(22/13\le\beta\le26/15\) up to \(O(1/n)\). In what follows exact linear computations can omit that \(O(1/n)\), since their strict margins or final allowed error absorb it. In particular
\[
 w\le34/195,\quad L_P\le7/39,\quad L_P-w\le1/39,\quad
 \beta+L_P-w\le26/15. \tag{5}
\]
These follow from \(L_P\le N/8-5\beta/4-w/4\) and \(w\ge1-\beta/2\).

For any further scaled point \(b\in S\), \(jP+kb\) forbids the interval
\[
 I(j,k)=\left[\frac{N-jh+B}{k},\,\frac{N-j\beta-B}{k}\right]
\]
of choices for \(b\). These are the exact Lev intervals in the present normalization; for \(j=2\) the same interval follows directly by pairing to represent a target in \(2P\): at most \(L_P-w+O(1/n)\) holes cost at most twice that margin at each end. A first chain \(I(9,1),I(7,2),I(5,3)\) covers from \(C-2\beta\) through the right end \(A_1\) of \(I(5,3)\). A second chain \(I(4,3),I(8,1),I(5,2),I(2,3)\) covers from the left end \(A_2\) of \(I(4,3)\) through the right end \(A_3\) of \(I(2,3)\). For a finite check of the interval margins, the exact feasible polytope of \((\beta,w,L_P)\) from (4) and the bounds just before (5) has vertices
\[
 (26/15,2/15,2/15),\quad
 (56/33,28/165,28/165),\quad
 (56/33,5/33,5/33),\quad
 (22/13,2/13,7/39).
\]
One checks this either by intersecting triples of the six bounding planes or by using \(w\ge1-\beta/2,\ L_P\ge w,\ 10\beta+8L_P+2w\le N,\ 11\beta+2L_P-2w\ge N\) and the two previously derived redundant bounds on \(\beta\). Evaluate the affine endpoints on those vertices: the first left endpoint is below \(C-2\beta\) by at least \(26/165\). In chain order, the five successive overlaps have forward margins \(4/15,7/45,8/99,2/15,1/45\), and reverse margins \(15/11,35/66,16/15,40/33,25/66\). Thus overlap holds with fixed slack. The remaining points of \(S\cap[1,E]\) lie in the middle band \(M=[A_1,A_2]\cap S\) or the high band \(H=[A_3,C]\cap S\), up to \(O(1)\) integer endpoints.

The widths of the entire two host intervals are respectively
\[
 A_2-A_1=(\beta-4w)/3\le 2/5,\qquad
 C-A_3=C-N/3+2(\beta+L_P-w)/3\le17/33.
\]
Also \(A_1\ge33/10,\ A_2\le34/9,\ A_3\ge76/15\), directly from (4)–(5) (in fact the first two are \(A_1\ge10/3,\ A_2\le124/33\)). Since the aggregate count exceeds 1 and \(w\le34/195\), each of \(M,H\) has positive mass, \(m=|M|/(3n/56)\ge1-34/195-17/33>31/100\), \(v=|H|/(3n/56)\ge83/195>17/40\), up to rounding. In particular both have fewer than \(9/100\) holes in scaled units in their own spans: the bounds on width minus mass are \(2/5-(1-34/195-17/33)\) and \(17/33-83/195\), respectively, both \(<9/100\). Both their difference gcds are 1 and their normalized Lev parameters are one whenever the normalized set is not a full interval, since neither span is as large as twice its count.

For each \(Q=P,M,H\), let \([q^-,q^+]\) be the interval centered in the span of \(Q\), of length equal to its scaled size (replacing the size by size-minus-one changes only \(O(1/n)\)). Thus if the span is \([u,v]\) and the hole length is \(\Delta_Q\), its endpoints are \(u+\Delta_Q/2,v-\Delta_Q/2\). For \(P\) and \(M\), Lev's interval of \(kQ\) contains all integer positions in the \(k\)-fold centered interval up to \(O(1/n)\) edge errors whenever \(k\ge4\): its endpoint margin \(2\Delta_Q\) is at most \(k\Delta_Q/2\). The \(10P,11P\) inequalities give \(p^+\le N/10+O(1/n)\), \(p^-\ge N/11-O(1/n)\). Also \(m^+\le N/5+O(1/n)\) by applying five \(M\)-summands: the left endpoint of the centered five-fold interval is below \(N\) since \(m^-\le A_2-m+O(1/n)\le34/9-31/100+O(1/n)\). Finally \(h^+\le C+O(1/n)\).

We now show the three mixed sums \(4M+H,\ P+2M+2H,\ 5P+2H\) each fill their respective sums of the centered intervals, up to \(O(1/n)\) at endpoints.
- For \(4M+H\) and \(5P+2H\), start from the Lev interval in \(4M\) or \(5P\). Its length is at least four times the mass of \(M\), or five times the mass of \(P\), respectively (up to \(O(1/n)\)), and exceeds each largest \(H\)-gap, which is at most \(\Delta_H+O(1/n)<9/100+O(1/n)\). Adding \(H\) by all its translates therefore gives a single consecutive interval, gaining its full span and in particular its centered length; repeat for the second copy if needed.
- For \(P+2M+2H\), start from a pair from the one of \(M,H\) with smaller hole length. The ordinary two-sum pigeonhole interval has margin at most \(2\min(\Delta_M,\Delta_H)+O(1/n)\) relative to the whole doubled span. Its length exceeds \(2(31/100-9/100)+O(1/n)\), larger than every gap in any additional summand (including \(P\), which has at most \(1/39+O(1/n)\) holes). Add the three remaining sets successively; all translates overlap. The result fills the desired centered sum because its total endpoint margin is at most
\[
 2\min(\Delta_M,\Delta_H)+O(1/n)
 \ \le\ (\Delta_P+2\Delta_M+2\Delta_H)/2+O(1/n).
\]

All three centered sum intervals have right endpoints strictly larger than \(N\): already \(p^+\ge24/13-O(1/n)\), \(m^+\ge33/10+31/100-O(1/n)\), \(h^+\ge76/15+17/40-O(1/n)\) suffice. Since \(n\notin S\), this forces
\[
 4m^-+h^-\ge N-O(1/n),\quad
 p^-+2m^-+2h^-\ge N-O(1/n),\quad
 5p^-+2h^-\ge N-O(1/n).
\]
Use weights \(2/22,7/22,3/22\): the total coefficient is 1 on each \(p^-,m^-,h^-\), so their sum is at least \(6N/11-O(1/n)\). The sum of the three scaled sizes is therefore at most
\[
 p^++m^++h^+-(p^-+m^-+h^-)+O(1/n)
 \le C+3N/10-6N/11+O(1/n)=1+O(1/n).
\]
This contradicts the assumed violation and completes the proof.
