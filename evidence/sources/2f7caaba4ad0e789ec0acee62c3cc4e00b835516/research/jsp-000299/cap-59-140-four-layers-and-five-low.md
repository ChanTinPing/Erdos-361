# The 59/140 cap: finish four layers and shorten the five-layer hole

This is an extension of the partial cap note, not a full proof of the candidate lower limit. For \(c=59/140\), the scaled semigroup upper \(10K/n\le1+o(1)\) on deep-divisibility sequences now holds throughout the four-layer band, and the remaining five-layer interval is shortened to \([32/39,59/70]\) in scaled multiplicity \(\beta=10a/n\). The three-layer hole is unchanged.

Set \(C=59/14\), \(N=10\), \(E=\lfloor cn\rfloor\) as before. In the \(L\)-layer band write \(P=S\cap[a,E-(L-1)a]\), with scaled count \(w=10|P|/n\) and span \(J_P=10(\max P-a)/n\). Then \(J_P\le C-L\beta+O(1/n)\) and the earliest layer contributes \(w+O(1/n)\). The exact-row computations all use the ordinary \(n+a\) Kneser enlarged window; a row with entries \(u_i\ge0\) is valid provided \(\beta\ge (C\sum u_i-10)/(1+\sum i u_i)\). We argue along any subsequential limit with scaled count \(>1\), so all lower bounds on \(w\) below retain fixed positive slack, and \(n\) is eventually divisible by every fixed modulus. Write \(g=\gcd(P-a)\), and after shifting by \(a\), dividing by \(g\), and applying [Lev Theorem 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2), the \(k\)-fold sum fills the congruence class \(ka\bmod g\) between
\[
 k\beta+B,\quad k\beta+kJ_P-B,\qquad
 B=\kappa\big(2J_P-g(\kappa+1)w\big)+O(1/n),
\]
where \(\kappa=\lfloor(\operatorname{span}/g-1)/(|P|-2)\rfloor\). Here \(\operatorname{span}\) in the formula for \(\kappa\) is an integer span before scaling by \(n/10\), and \(J_P\ge gw-O(1/n)\). Full progressions after normalization fill their actual entire interval and can be treated directly (using the limiting \(\kappa=1\) formula with \(B=o(1)\)).

## 1. Four layers, lower omitted interval

On \([107/112,48/49]\) the weighted sum
\[
 [4(2,0,1,0)+8(1,2,0,0)+3(0,0,4,1)]/13
\]
has coefficients \(16/13\) on the first three layers and \(3/13\) on the last. Thus failure gives \(w>(16-15\beta)/13\). Since \((C-4\beta)/[(16-15\beta)/13]<4\) throughout, the difference gcd is at most 3; \(\kappa\le3\) for \(g=1\) and \(\kappa\le1\) for \(g=2,3\). When \(g=2\), the endpoints of \(10P\) are at most \(2\beta+2C-4w\) and at least \(10\beta+20w\), respectively, and enclose the even target. When \(g=3\), \(9P\) encloses the target in the divisible-by-3 class: its endpoints are at most \(\beta+2C-6w\) and at least \(9\beta+27w\). All bounds here and below disregard vanishing rounding, which is harmless either by a fixed numerical margin or by the fixed strict excess in \(w\).

When \(g=1\), the \(10P\) right endpoint is at least \(10\beta+(10+\kappa(\kappa-1))w\), and exceeds 10 (already \(10\beta+10w>10\)). If the left endpoint is at least 10, solve \(10\beta+B\ge10\) for a lower bound on \(J_P\). Substituting that lower bound into the \(9P\) right endpoint gives respectively
\[
 35-26\beta+9w,\qquad
 25/2-7\beta/2+27w/2,\qquad
 5+4\beta+18w\qquad(\kappa=1,2,3).
\]
All are above 10 by the stated bound on \(w\). For the \(9P\) left endpoint insert \(J_P\le C-4\beta\), which gives \(2C+\beta-2w,\ 4C-7\beta-6w,\ 6C-15\beta-12w\) respectively, all below 10. Thus either \(10P\) or \(9P\) hits \(n\).

## 2. Four layers, upper omitted interval

On \([251/252,59/56]\), the combination
\[
 (2,0,1,0)/10+(1,2,0,0)/2+3(1,0,3,0)/10
\]
covers the first three layers. Failure forces \(w>1-9\beta/10\), and \(w\le C-4\beta+o(1)\) reduces to \(\beta\le225/217\). This gives \(g\le2\), with \(g=2\) possible only when \(\beta\le155/154\), since \(2w\le C-4\beta+o(1)\). Also \(\kappa\le2\) for \(g=1\) and \(\kappa\le1\) for \(g=2\).

For \(g=1,\kappa=2\), the \(9P\) left endpoint is at most \(4C-6-8\beta/5<10\), and the right at least \(9\beta+16w>10\) (use \(J_P\ge2w-o(1)\)). For \(g=2\) and \(a\) even, the \(9P\) left endpoint is at most \(2C-4+23\beta/5<10\), and the right at least \(9\beta+18w>10\); it is the even class. In the two remaining cases we derive interval *capacities* of selected points:

- **\(g=1,\kappa=1\).** The \(9P\) left endpoint is below 10 already by \(J_P\le C-4\beta\). Therefore its right endpoint must be \(\le10+o(1)\), giving \(9\beta+7J_P+2w\le10+o(1)\). Hence the maximum point of \(P\) is \(\le8/7-\beta/35+o(1)\), and
\[
 B\le (2/7)(1-9\beta/10)+o(1).
\]
For any \(2\le k\le9\) the \(kP\) right endpoint is at least \(k(\beta+w)-o(1)>k(1+\beta/10)-o(1)\). Thus for every \(1\le j\le9\), if \(b\) is a scaled selected point, \(kP+jb\) rules it out in
\[
 \left[ (10-k(1+\beta/10))/j,\quad
 (10-k\beta-(2/7)(1-9\beta/10))/j\right],
\]
up to vanishing endpoints. The part of the earliest layer above \(8/7-\beta/35\) is also unavailable.
- **\(g=2,\ a\) odd.** The \(kP\) interval fills the corresponding parity class from at most \(k\beta+2C-4-22\beta/5+o(1)\) to at least \(k(\beta+2w)-o(1)>k(2-4\beta/5)-o(1)\). For each parity \(p\in\{0,1\}\) the analogous forbidden interval for \(b\) is
\[
 \left[ (10-k(2-4\beta/5))/j,\quad
 (10-k\beta-(2C-4-22\beta/5))/j\right]
\]
when \(k+jp\) is even. The earliest positive layer is entirely odd. Each parity's allowed span counts at half the physical rate.

The fixed exact verifier computes the measure of the surviving physical positions between any two layer cutoffs, which bounds the relevant Apéry slice sum \(\sum_{i\le p<j}z_p\) using the difference of the two exact tail counts. It computes separate forbidden unions for the two parities where needed. The union length is affine wherever the order of all endpoints and layer cuts is fixed, so the finite partition inserts every order-change point and computes the affine function from the exact endpoint areas. Nonnegative exact dual weights combining these and the ordinary valid rows certify the upper at both ends of every cell. The implementation relies on the prior exact arithmetic checker; floating point only proposes weights. The replay certificate is **PASS 91 cells for \(g=1\) (max \(102647/1027530<1/10\)) and 17 cells for \(g=2\) (max \(81/880<1/10\))** in original \(n\)-normalized units. The finite number of constraints absorbs all \(o(1)\) roundings. This closes four layers.

## 3. Five layers, lower part of the hole

For \(123/154\le\beta\le32/39\) the combination
\[
 (2,0,0,1,0)/2+(0,3,0,0,0)/3+
 (0,0,4,0,0)/6+(0,0,2,3,0)/6
\]
covers the first four layers, so failure forces \(w>1-7\beta/6\). The ratio \((C-5\beta)/(1-7\beta/6)\) is decreasing here and smaller than 4, giving \(g\le3\), \(\kappa\le3\) if \(g=1\) and \(\kappa\le1\) otherwise. For \(g=2,3\) the congruence class of \(12P\) contains the target. Its left endpoint is at most \(12\beta+2(C-5\beta)-4w\), and its right is at least \(12\beta+24w\), enclosing 10. For \(g=1,\kappa=1\), \(12P\) again fills 10, since the left is at most \(13\beta/3+2C-2\) and the right at least \(12\beta+12w\).

For \(g=1,\kappa=2,3\), the right endpoint of \(12P\) is again above 10. If its left is at least 10, solve \(12\beta+B\ge10\) for a lower bound on \(J_P\), as in the lower four-layer case. Its substitution into the \(11P\) right endpoint gives respectively
\[
 35/2-10\beta+33w/2>34-117\beta/4\ge10,\qquad
 25/3+\beta+22w>(91-74\beta)/3>10.
\]
The left endpoint of \(11P\) is at most \(4C-6-2\beta\) or \(6C-12-5\beta\), respectively, both below 10. This closes the indicated lower part of the five-layer hole. The remaining gaps at this cap are the three-layer \([31/28,37/28]\) and the upper five-layer \([32/39,59/70]\).
