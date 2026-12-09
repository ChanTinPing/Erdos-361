# 37/84 cap: complete certification of the remaining four-layer window

**Scope.** This proves the semigroup upper \(3n/28+o(n)\) for the four-layer branch of JSP-000299 / Erdős #361 with scaled minimum \(\beta=28a/(3n)\in[101/117,1]\), uniformly along sequences with \(\operatorname{snd}(n)\to\infty\). Here \(a\) is the least positive semigroup element, and "four layers" means \(C-4\beta\le\beta<C-3\beta\) in the normalization below. The independent outer-strip exact replay covers both remaining four-layer ranges \([37/45,101/117]\) and \([1,37/36]\); the companion cap proof handles other layer counts. No assertion about every fixed residue class or the complete accumulation spectrum is made here.

## 1. Analytical reductions to the boxes
Scale both positions and counts by \(3n/28\); the target is \(N=28/3\), and the cap is \(C=37/9\) after rounding \(o(1)\). Assume a sequence of fixed positive excess over scaled mass 1; pass to limits of the bounded parameters and normalized prefixes. Write \(P\) for the positive points no higher than \(C-3\beta\), \(M\) for its maximum and \(w\) for its scaled mass. For a true positive modulus \(b\in S\), \(R_b(t)\) is the normalized number of Apéry representatives no higher than \(t\), including 0. A sum of \(h\) threshold classes with total threshold at most \(N+b\) misses \(N\bmod b\) after an \(O(1)\) unscaled endpoint shave. Indeed any sum in that class with value \(<n+b\) could be filled by copies of the integer modulus to reach \(n\). Kneser's theorem thus gives \(\sum R_b(t_i)\le b+o(1)\): the stabilizer contains no target class (it is itself inside the sumset, as the sumset contains 0), so its index \(d\) does not divide \(n\) and \(d\ge\operatorname{snd}(n)\). The lost mass is at most \((h-1)b/\operatorname{snd}(n)+o(1)\), uniformly for bounded \(h\). If a threshold is nonnegative but below the smallest positive point, it contributes only \(o(1)\).

For the actual minimum modulus and the four ordinary thresholds denote the scaled Apéry masses \(x,y,z,w+o(1)\). The tuple \(x+y+z\) is feasible because \(3C-3\beta\le N+\beta\) for \(\beta\ge3/4\). Thus \(w>1-\beta\), with a positive margin along the violating sequence, and \(M\ge\beta+w\ge1\). For \(\beta\ge8/9\), let \(\delta=3-3\beta\), and let \(y',z'\) use the respective thresholds lowered by \(\delta\). In the rows \(2x+z'\), \(x+y+y'\), and \(y+3z\), the first two threshold sums equal \(N+\beta\) and the last is below it. The subtractions \(y-y'\) and \(z-z'\) concern **the same** length-\(\delta\) residue arc modulo \(a\), so their sum is at most \(\delta+o(1)\). Weighing the three rows by \(4/13,5/13,3/13\) gives \(x+y+z\le(15-3\beta)/13+o(1)\). Therefore \(w>(3\beta-2)/13\) on this second range. All masses here are already position-scaled, not fractions of one modulus.

There are two true physical gaps, tested for any possible selected point \(b\):
* \(b\in[(C-\beta)/3,10/9]\) is impossible on the excess branch. The first three layers modulo \(b\) include the entire capped count (last threshold is at most \(\beta\)). Their valid Kneser rows \((2,0,1),(1,2,0),(0,2,2)\), with weights \(2/5,1/5,3/10\), pay for those layers by \(9b/10\le1\). Validity needs \(b\ge64/63\), which the given range ensures.
* \(b\in[(C-\beta)/2,8/5]\) is impossible whenever the interval is nonempty. Analogously use two layers and rows \((2,1),(0,4)\) with weights \(1/2,1/8\), giving \(5b/8\le1\); validity requires only \(b\ge3/2\).

In particular the maximum \(M\) of \(P\) is either low-only (\(M\le(C-\beta)/3\)) or high (\(M\ge10/9\)), and \(M\le C-3\beta\). The first physical gap gives total early capacity at most \((C-4\beta)/3+(C-3\beta-10/9)_+\), contradicting the stronger \(w\) bound for \(\beta\ge794/801\); this optional global cut is not needed for the baseline replay. In the low-only case \(M-\beta<(2w)\) with fixed slack, using \(w>1-\beta\) through \(17/18\) and the stronger bound for \(\beta\ge15/16\). The integer difference gcd is 1 and the integer Lev parameter is 1 (full interval treated directly).

Put \(B=2(M-\beta-w)\). The 9-fold interval starts below \(N\) since \(9\beta+B=7\beta+2M-2w\le7\beta+2(C-\beta)/3-2w<N\) for \(\beta\le1\); the 10-fold interval ends above \(N\) because \(10M-B=8M+2(\beta+w)\ge10>N\). Consequently
\[
 9M-B\le N\le 10\beta+B,\qquad
 w\le\min\{(N-2\beta-7M)/2,\ 4\beta+M-N/2\}.
\]
Since \(w>1-\beta\), these imply \(M\le22/21\) and \(\beta\ge97/105\). In the sparse branch, more physical gaps become available: for \(j\ge3,k\ge1,r,s\ge0\), a selected \(t\) cannot lie in the strict interior of
\[
 \left[
 (N-r\beta-(s+j)M+B)/k,\quad
 (N-(r+j)\beta-sM-B)/k
 \right].
\]
Indeed \(jP+ra+s\max P+kt\) then fills the target, using the consecutive \(\kappa=1\) interval. In an input rectangle \([a_0,a_1]\times[m_0,m_1]\), use \(B\le2(m_1-a_0-W)\) where \(W\) is the rectangle lower bound on \(w\). Use the large lower endpoint and the small upper endpoint over the rectangle, so every masked cell is truly empty in the limit.

## 2. The exact prefix rows
For subdivision denominator \(H\), put \(t_i=C-i/H\) and \(F_i=|S_{>0}\cap[1,t_i(3n/28)]|/(3n/28)\) in the limit. Indices at/after \(D=\lceil H(C-a_0)\rceil\) are zero: those thresholds are at or below the true minimum (one endpoint point has zero limiting mass). There are monotonicity, physical slope \(F_i-F_{i+1}\le1/H\) and minimum cutoff rows, and gap masks from §1. The maximum \(M\) clears all thresholds strictly between \(m_1\) and \(C-3a_1\) of new positives. Hence \(F_{\lfloor3Ha_0\rfloor}\ge w\) and \(F_{\lceil3Ha_1\rceil}\le w\), regardless of rounding.

For each modulus known to be selected, for example \(a,M,2a,a+M,2M,3a\) (and four further selected sums in the enhanced stage), bound it by \([l,r]\) with \(k_1=Hl,\ k_2=Hr\) integral. Closure under adding that modulus gives exactly \(R_b(t)=F(t)-F(t-b)\) in the limit, since the positive nonminimal representatives are exactly the translates by \(b\) of semigroup elements (a single translate of 0 has zero mass). Hence
\[
 F_i-F_{i+k_1}\le R_b(t_i)\le F_i-F_{i+k_2}.
\]
This proves the adjacent Apéry monotonicity row and the unit Apéry cap row. Any tuple of \(h\) thresholds with \(\sum t_i\le N+l\) gives \(\sum(F_i-F_{i+k_1})\le r\) by §1. The floating-point maximizer searches for such tuples by exact-index dynamic programming; every proposed tuple independently checks the budget and is turned into an integer-coefficient row with the indicated rational right-hand side.

Additional enhanced rows are as follows.
* **Reflection:** for a real known anchor \(z=ra+sM<n\), put \(T=N-z\) and bound it by \([T_l,T_r]\). If \(i<j\), set \(p=\max(0,\lceil H(2C-T_l)\rceil-j)\) and \(q=\min(D,\lfloor H(2C-T_r)\rfloor-i)\). When \(p\le q\), the interval \([t_q,t_p]\) reflects under every such \(T\) into \([t_j,t_i]\). The two masses cannot jointly exceed the length of the latter interval, since a point and its reflected point in \(S\) would fill \(n\). This gives \(F_i-F_j+F_p-F_q\le(j-i)/H\), valid even if the intervals overlap.
* **Interval translation:** \((t_j-l,t_i-r]\) translates under every actual \(b\in[l,r]\) inside \((t_j,t_i]\). Thus \(F_{i+k_2}-F_{j+k_1}\le F_i-F_j\) whenever the earlier interval is nonempty. This is stronger than summing adjacent rows with widened endpoints.
* **Integer sumset growth:** for \(t_i\ge a_1\) at or below \(C-3a_1\), the prefix through \(t_i\) is nonempty and lies in \(P\); add \(h-1\) copies of the prefix through \(C-\lceil3Ha_1\rceil/H\), also nonempty in these rectangles. The elementary \(|U+V|\ge|U|+|V|-1\) on the integer line yields mass at least \(F_i+(h-1)F_{\lceil3Ha_1\rceil}\) in the position interval between \(ha_0\) and \(t_i+(h-1)m_1\). Round the containing endpoints outward, and add its prefix-difference row if its top is inside the cap. For a limiting grid threshold equal to a moving minimum, include it before taking the limit or count one endpoint separately; either choice has the same limiting mass.

The sparse stage also adds the gap masks in §1 and the upper row on \(F_{\lceil3Ha_1\rceil}\) from the hypotheses \(w\le14/135-1/110\) and the two preceding 9/10 inequalities. All generated rows hold for the limiting hypothetical excess; the fixed grids avoid any interchanging of unbounded errors.

## 3. Certificate and coverage
Exact replay source; run with \(\texttt{OPENBLAS\_NUM\_THREADS=1 OMP\_NUM\_THREADS=1 python verify-cap-37-84-four-layer-boxes.py all}\), or last argument \(\texttt{sparse288}\) to replay the four hardest cells.

Every accepted bound is an exact nonnegative rational combination of the generated rows whose first coefficient is positive. Negative spill on other coordinates can be paid by \(0\le F_i\le C\); after this payment the verified bound is \(F_0\le1\). If the approximate solver instead reports infeasibility, the program demands a separate rational Farkas combination with strictly negative paid right-hand side. Float optima or statuses alone are never accepted.

* The initial 235 possible boxes at \(H=72\) give 215 exact passes; refine the other 20.
* At \(H=144\), 71 of their 80 children pass by the baseline. All high-\(M\) children are covered. Of the nine low-\(M\) residual cells, \((132,149)\) is excluded by \(\beta\ge97/105\); four are paid by the enhanced reflection/translation/growth rows. The remaining addresses are \((134,148),(134,149),(135,148),(135,149)\).
* In these four cells, the analytic dense result closes all \(w\ge14/135-1/110\) by centered endpoints of four dense sumset bands. For \(w\le14/135-1/110\), three cells pass directly at \(H=144\); all four \(H=288\) children of the remaining \((135,149)\) pass with the additional real Lev gaps. The final hardest-cell wrapper replays \(\texttt{PASS sparse288 288 4}\).

Thus no four-layer sequence in the stated window can have positive scaled excess. The fixed upper concerns \(\operatorname{snd}(n)\to\infty\); in the complete cap package the universal lower construction and any deeply divisible subsequence convert it to a global liminf statement, not to all-\(n\) equality.
