# Cap 37/84: exact closure of the five-, six-, and seven-layer bands

Let \(S\) have Frobenius number \(n\), multiplicity \(a\), and assume \(\operatorname{snd}(n)\to\infty\) as before. At cap \(c=37/84\), this note gives \(|S\cap[1,\lfloor cn\rfloor]|\le(3/28+o(1))n\) throughout \(c/8\le a/n\le c/5\), i.e. five to seven nontrivial layers. Write scaled units \(3n/28\), with \(C=37/9,\ N=28/3,\ \beta=a/(3n/28)\). The fixed larger multiplicity note gives the other partial ranges and normalization.

## 1. Ordinary and virtual aligned layers

A modulus \(a\) layer at arbitrary positive scaled threshold \(t\) has scaled size \(z(t)=|R(t\cdot3n/28)|/(3n/28)\), with floor convention; the count is \(\sum_{i=0}^{L-1}z(C-i\beta)+O(1/n)\). Use the standard enlarged-window Kneser rule, in scaled form \(\sum z(t_i)\le\beta+o(1)\) if \(\sum t_i\le N+\beta\). In addition, \(\sum z(t_i)\le z(u)+o(1)\) if \(\sum t_i\le u\le C\): the residue sum is included in the threshold \(u\) sublevel, and its stabilizer has index at least \(\operatorname{snd}(n)\), because the sumset contains zero but omits the target. Decreasing each integer threshold by one at equality makes these claims valid with the same negligible endpoint errors. One-target endpoint bounds for the true integer set below any threshold are also available with targets \(n-ja\), since adding \(j\) copies of \(a\) would hit \(n\).

The enhanced phase constraint is as follows. For \(t_i=C-i\beta/Q\), write \(z_i=z(t_i)\). Fix \(u\) and \(0<d\le Q\). Each difference \(z_i-z_{i+d}\) for \(i=u,u+Q,u+2Q,\dots\) counts Apéry minima in a physical slice translated from the top slice \((t_{u+d},t_u]\) by a nonnegative multiple of \(-a\) in integer units. Their residue classes are distinct because each has a unique minimum, and the slices are disjoint. Translating every actual minimum back upwards by the corresponding multiple of \(a\) is injective and produces true selected integers in the top physical slice. Thus
\[
 \sum_{i=u,u+Q,\ldots}(z_i-z_{i+d})
 \le\text{scaled capacity of permitted integers in }(t_{u+d},t_u]+o(1).
 \tag{1}
\]
Without structural input the capacity is \(d\beta/Q\); a known physical forbidden interval in the top slice reduces the budget, including parity-specific forbiddance. This uses the same principle as the 59/140 five-layer proof.

For \(\alpha=a/n\), the ordinary grid covers all but these exceptional closed intervals:
\[
\begin{array}{c|l}
L=5 &[23/294,9/112],\ [1/12,16/189]\\
L=6 &[1/14,37/504]\\
L=7 &[23/378,37/588].
\end{array}
\]
The aligned-phase driver directly covers the exceptional five- and seven-layer ranges using (1), the window rows, interval capacities and threshold monotonicity with \(Q=8\) or \(24\). Its rows are checked at each \(\beta\)-cell left endpoint for admissibility throughout; any selected endpoint branch agrees at both ends. The final linear combination uses only verified nonnegative rational multipliers and exact upper comparisons, paying any missing coefficient using \(0\le z_i\le\beta\). A larger ordinary or virtual layer collection is not required. The immutable replays passed **39 ordinary cells** (maximum \(3/28\) in units of \(n\)) and **48 virtual five- and seven-layer cells** (maximum 1 in scaled units).

## 2. Six layers: add actual forbidden slices

The exceptional six-layer range is \(\beta\in[2/3,37/54]\). If the normalized count exceeds 1 by a fixed amount, the earliest physical set \(P=S\cap[a,\lfloor cn\rfloor-5a]\) has scaled size
\[
 w>W=1-10\beta/7,\qquad L_P\le C-6\beta<3W,
\]
where \(L_P\) is its span in scaled units. Indeed its earliest layer counts it up to \(O(1/n)\); the preceding five residue fractions have sum at most \(10/7+o(1)\), by the tuple weights \(3,1,1,2,3\) divided by 7 on
\[
 (0,0,4),\quad(0,1,3),\quad(1,1,2),\quad(1,1,4,4),\quad(2,2,3,3),
\]
where entries are layer indices with repetitions. Hence the difference gcd \(g\le2\), and the [shifted Lev interval](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) has parameter \(\kappa\le2\) if \(g=1\), or \(\kappa=1\) if \(g=2\). Its \(j\)-fold endpoints in scaled units, on the progression \(ja\bmod g\), are \(j\beta+B\) and \(j(\beta+L_P)-B\), where \(B=\kappa(2L_P-g(\kappa+1)w)+o(1)\).

The case \(g=1,\kappa=2\) gives \(N\) in \(13P\): the left endpoint is at most \(4C-6-17\beta/7<N\), while the right is at least \(13\beta+24w>24-149\beta/7>N\). If \(g=2,\ a\) even, use \(13P\) again, now all terms and the target are even: its left endpoint is at most \(2C-4+47\beta/7<N\), and right at least \(13\beta+26w>26-169\beta/7>N\). Thus only \(\kappa=1\) remains, with \(g=1\) or \(g=2\) and \(a\) odd. In the odd case physical capacity \(w\le(C-6\beta)/2+o(1)\) already bounds \(\beta\le133/198\).

For the first remaining case choose \(j_0=13\); for the second choose \(j_0=12\) so the interval is in the target parity. In both cases the left endpoint is below \(N\) using \(w>W,\ L_P\le C-6\beta\); hence the right endpoint is at most \(N+o(1)\), and
\[
 L_P\le U=\min\left(C-6\beta,\frac{N-j_0\beta-2gW}{j_0-2}\right)+o(1).
\]
Here \(L_P\ge gw-o(1)\). For every \(j\ge2\), the \(jP\) interval therefore starts by \(j\beta+2U-2gW+o(1)\), and extends through \(j(\beta+gW)-o(1)\). A true new element \(b\) with \(jP+kb\) in the target progression cannot lie in
\[
 \left[\frac{N-j(\beta+gW)}k,\
       \frac{N-j\beta-2U+2gW}k\right] ,
 \tag{2}
\]
up to boundary errors. When \(a\) is odd and \(g=2\), even \(k\) requires even \(j\) but forbids both parities of \(b\); odd \(k\) forbids exactly \(b\equiv j\bmod2\). These facts use only deep divisibility to ensure \(n\) is even.

The six-layer source verifier computes a constant forbidden subset of (2) over each cell by maximizing the affine lower endpoint and minimizing each affine upper candidate at endpoints. Since the actual upper endpoint is the max of the two affine candidates from \(U\), the maximum of their endpoint minima safely underestimates it. It subtracts only the guaranteed common intersection with each moving top slice, using the average of the two parity-specific forbidden lengths (integer counts in fixed parity differ from those half-lengths by bounded rounding). The same exact dual calculation then works with these stronger versions of (1). The fixed source replay certified **50 rational cells** for \(g=1\), max \(108077119/108108000<1\), and **50** for \(g=2,\ a\) odd, max \(399089/399168<1\).

This closes the whole asserted range. Together with the separate ordinary \(L=8,\ldots,16\) grid and the arbitrary-cap rank plus rounding argument down to zero multiplicity, the unresolved multiplicities for the candidate exact liminf at this cap are \(L=4\) and the narrow \(L=3,\ g=1,\ \kappa=3\) remainder. No Lean formalization or award acceptance is claimed.
