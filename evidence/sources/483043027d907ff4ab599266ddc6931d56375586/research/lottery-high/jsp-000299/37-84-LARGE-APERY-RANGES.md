# Cap 37/84: the upper two multiplicity ranges and a restricted three-layer remainder

Let \(c=37/84,\lambda=3/28\), and let \(S\) be a numerical semigroup of Frobenius number \(n\), multiplicity \(a\), with \(\operatorname{snd}(n)\to\infty\). Scale positions and counts by \(\lambda n\):
\[
 C=c/\lambda=37/9,\quad N=1/\lambda=28/3,\quad \beta=a/(\lambda n).
\]
We seek count at most 1. This note proves it for \(\beta\ge C/3\), and in the three-layer band \(C/4\le\beta\le C/3\) restricts a fixed positive excess to \(\beta\in[10/9,32/27]\) with difference-gcd 1 and shifted Lev parameter \(\kappa=3\). These restrictions do not close the entire lower-limit question.

The standard enlarged-window rule bounds the sum of Apéry densities by \(1+o(1)\) when their thresholds sum to at most \(N+\beta\). Here all formulae are read in subsequential limits under a fixed positive excess, so the finitely many rounding allowances tend to zero. Let \(V(t)\) be the Apéry density modulo \(a\) at scaled threshold \(t\), and \(x_i=V(C-i\beta)\). With \(L\) layers, the scaled selected count is \(\beta\sum_{0\le i<L}x_i+o(1)\). The generic row \(\mathbf p\) is valid from \(\beta\ge(C\sum p_j-N)/(1+\sum jp_j)\). We also repeatedly use the one-target endpoint rule: for a real-scaled integer point set in \([u,v]\) whose \(k\)-fold sum misses an integer target \(T\), its scaled count is at most \(\max(T/k-u,v-T/k)+o(1)\).

## 1. A three-fold adjustable modulus forbids a whole interval

If the scaled count exceeds 1 by a fixed margin, \(S\) has no selected point of normalized position
\[
 b\in[D,3],\qquad D=(N-3\beta)/2
 \tag{1}
\]
apart from harmless rounding when using normalized limiting endpoints. Indeed choose the actual integer point \(b'=b\lambda n\) as modulus. In the cap truncated to \(\lfloor(n+b'-1)/3\rfloor\), the positive selected points have distinct residues modulo \(b'\), since the truncation is below \(a+b'\). Add zero, which changes the number of residues by at most 1. The triple sum of those residues misses \(n\bmod b'\): an integer witness would be below \(n+b'\) and could pad by \(b'\) to \(n\). Its stabilizer has index at least \(\operatorname{snd}(n)\), giving at most \(b/3+o(1)\) in scaled units below the truncation. The full count is then at most
\[
 \max(b/3,C-N/3)+o(1)\le1+o(1).
\]
This is the adjustable-modulus proof from the second quarter-band crossing, now with three copies.

If \(\beta\ge C/2> N/5\), then either \(a\) itself falls in (1) or \(\beta\ge3\). In the latter case the three-term endpoint rule on the cap gives at most \(\max(N/3-\beta,C-N/3)=1\). This closes the one-layer case (and the empty cap is trivial).

## 2. Two layers

For \(C/3\le\beta\le C/2\), let \(P=S\cap[a,E-a]\), \(E=\lfloor cn\rfloor\), of scaled size \(w=\beta x_1+o(1)\) because its positive witnesses are injective modulo \(a\). The gap (1) implies \(P\subset[\beta,D]\) in scaled units. If \(\beta\ge N/5\), the point \(\beta\) itself is forbidden. Thus only \(\beta\le N/5\) is needed for this branch.

* For \(\beta\le3/2\), set \(s=N+\beta-2C=10/9+\beta\). The virtual threshold gives \(2x_0+V(s)\le1+o(1)\), and counting physical witnesses in \(P\) gives \(x_1-V(s)\le(D-s)_+/\beta+o(1)\) when \(s\le C-\beta\) (or the inequality is automatic otherwise). The row \(x_0+2x_1\le1+o(1)\) is always available. Add these inequalities and multiply by \(\beta/3\) to obtain \((2\beta+(D-s)_+)/3+o(1)\le1+o(1)\): if \(s<D\), the numerator is \(32/9-\beta/2\), and otherwise it is \(2\beta\).
* For \(3/2\le\beta\le8/5\), use \(2x_0+x_1\le1+o(1)\) and \(4x_1\le1+o(1)\). Their half-weight and eighth-weight sum gives \(\beta(x_0+x_1)\le5\beta/8+o(1)\le1+o(1)\).
* Finally suppose \(\beta\ge8/5\). A fixed excess and \(2x_0+x_1\le1+o(1)\) give \(w>2-\beta\). The shifted span \(L_P=\max P/(\lambda n)-\beta\) is at most \(D-\beta=(N-5\beta)/2<2(2-\beta)<2w\); hence the difference gcd is 1 and the shifted Lev parameter is 1. In [Lev’s interval](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2), the five-fold left endpoint is \(5\beta+2L_P-2w\le N-2w\), while the right endpoint is \(5\beta+3L_P+2w\ge5\beta+5w>10>N\). This contains \(n\) in integer units, contradiction.

## 3. Three layers: gap, density, and the remaining Lev parameters

For \(C/4\le\beta\le C/3\) let \(P=S\cap[a,E-2a]\), of scaled size \(w=\beta x_2+o(1)\). As above its witnesses are injective modulo \(a\). The rows
\[
 x_0+2x_1,\quad 2x_0+x_2,\quad 5x_2
\]
are admissible throughout. With weights \(1/2,1/4,3/20\) they pay the entire \(\beta\le10/9\) region, since their total weight is \(9/10\). From the first two rows alone any fixed excess implies
\[
 w>4/3-\beta,\qquad L_P\le C-3\beta.
 \tag{2}
\]
Now suppose \(\beta\ge10/9\), so the gap (1) is available. Adding \(a\) to any point in \(P\) stays below 3, hence must stay at or below \(D\). Doubling each point of \(P\) likewise avoids the gap, so in scaled units
\[
 P\ \subset\ [\beta,D/2]\ \cup\ [3/2,D-\beta].
 \tag{3}
\]
For \(\beta\ge4/3=N/7\), the selected point \(2\beta\) itself is in (1), impossible. When the upper portion of (3) is empty, the seven-term endpoint rule around \(N/7=4/3\) gives \(w\le4/3-\beta\), contradicting (2). Thus retain a nonempty upper portion, with min/max \(h,H\).

### The upper-edge band \(\beta\ge32/27\)

Put \(\Delta=3-D\). Each upper point \(h'\) forbids low points in the interval \([D-h',3-h']\), by closure and (1). If two consecutive such intervals do not overlap, the sum of all intervening uncovered lengths is at most the number of high-interval holes (in scaled units), minus \(\Delta\), up to \(o(1)\). Precisely these lengths are the positive parts of consecutive high-point gaps minus \(\Delta\); they sum to at most \(H-h-v-\Delta+o(1)\) when positive, with \(v\) the upper-portion count. There are uniformly boundedly many positive summands because \(\Delta\ge1/9\). The low exterior pieces have combined capacity \(D-H-\beta+(D/2+h-3)_+\). Adding the upper count yields
\[
 w\le2D-\beta-h-3+(D/2+h-3)_+\le29/6-4\beta\le4/3-\beta.
\]
The penultimate step uses \(D\le3,\ h\ge3/2\), and the final one uses \(\beta\ge7/6\). Thus only connected moving intervals remain, and the two exterior capacities apply without additional interior gaps.

Put \(m=N/6=14/9\) and \(R=(D/2+h-3)_+\). With the six-term endpoint bound on the upper portion we can use \(v\le\min(H-h,\max(m-h,H-m))\). If the max is \(H-m\), we obtain
\[
 w\le D-\beta-\max(h,m)+R
 \le\max(D-\beta-m,3D/2-\beta-3)\le4/3-\beta.
\]
The last two affine estimates hold from \(32/27\). If the max is \(m-h\), then \(h\le m\) and \(R=0\) in this band. The low part is contained in \([\beta,D-H]\); put \(m'=(N-2h)/5\). Five low terms cannot sum to \(N-2h\), because \(h\) is selected. If the resulting low cap is \(m'-\beta\), add the upper cap \(m-h\) to obtain \(w\le119/90-\beta<4/3-\beta\). If the low cap is \(D-H-m'\), use \(v\le H-h\) and get \(w\le19/10-3\beta/2\le4/3-\beta\). This eliminates the upper-edge band.

### Difference-gcd restrictions in the middle

It remains \(10/9\le\beta\le32/27\). By (2), \(L_P<4w\), so the difference gcd \(g\le3\) and the shifted Lev parameter \(\kappa\le3\) (with \(\kappa=1\) for \(g=2,3\)). The normalized Lev interval in \(jP\), on the arithmetic progression \(ja\bmod g\), has endpoints
\[
 j\beta+B,\quad j(\beta+L_P)-B,\qquad B=\kappa(2L_P-g(\kappa+1)w),
\]
up to \(o(1)\), for \(j\ge2\kappa\). A high point \(h\) forbids the *whole* interval \([D-h,3-h]\subset[\beta,H]\) for points of \(P\), using \(h+\beta\le D\), \(h\ge3/2\) and \(H\ge h\). Therefore \(L_P\ge g w+\Delta\).

* If \(g=2\), \(6P\) is even and \(n\) is even. Its left endpoint is at most \(2C-4w<N\), while its right endpoint is at least \(6\beta+12w+4\Delta>28-2N=N\). Thus it hits the target.
* If \(g=3\), again \(6P\) is in the target congruence class. Its left endpoint is at most \(6\beta+2C-8<N\), and its right endpoint at least \(6\beta+18w>24-12\beta\ge N\).
* If \(g=1,\kappa=1\), the left endpoint of \(7P\) is at most \(3\beta+50/9<N\) while the right is at least \(7\beta+7w>N\).
* If \(g=1,\kappa=2\), use the **exact integer** lower endpoint of \(7P\). Put \(\ell=\max P-a,\ p=|P|\), both unscaled. The definition \(\kappa=\lfloor(\ell-1)/(p-2)\rfloor=2\) implies \(\ell\le3p-6\). Thus the exact Lev offset \(B'=4\ell-6p+8\) is at most \(2\ell-4\). The actual integer \(\max P+a\) is strictly below \((n-3a)/2\) by (1), since \(\max P+a\le E-a\le3\lambda n\). Therefore \(7a+2\ell<n\), and the left endpoint \(7a+B'\) is strictly below the target. Its right endpoint has a fixed margin above the target, since in scaled units it is at least \(7\beta+12w+o(1)>16-5\beta>N\). This eliminates \(\kappa=2\), including the limiting equality shape.

Thus the three-layer work leaves only the explicitly stated middle \(g=1,\kappa=3\) situation. This draft makes no claim of a complete upper bound at this cap.
