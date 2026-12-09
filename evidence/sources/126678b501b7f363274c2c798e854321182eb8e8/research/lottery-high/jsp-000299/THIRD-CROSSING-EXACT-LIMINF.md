# Third crossing: exact lower limit at 67/220 and 153/220

For the prescribed distinct-subset extremum \(F(n,E)\) of [JSP-000299](https://arxiv.org/html/2611.17205v1#S9), the third quarter-to-third crossing is closed:
\[
 \liminf_{n\to\infty}\frac{F(n,\lfloor(67/220)n\rfloor)}{n}=\frac3{55},\qquad
 \liminf_{n\to\infty}\frac{F(n,\lfloor(153/220)n\rfloor)}{n}=\frac14.
\tag{1}
\]
In each case the normalized count converges to the indicated value along **every** sequence with \(\operatorname{snd}(n)\to\infty\), where \(\operatorname{snd}(n)\) is the least positive nondivisor of \(n\). The proof does not determine the upper limit or the full limit set.

For \(c=67/220\), take all integers \(n/4<j\le cn\). Up to three generators sum to less than \(n\), and four or more greater than \(n\); hence even with repetitions \(n\) is avoided. The count is \((c-1/4)n+O(1)\). This gives the lower bound \(3/55\) on all targets, in accordance with the single-interval lower envelope.

For the upper bound, the uniform semigroup reduction reduces to a numerical semigroup \(S\) of Frobenius number \(n\), with an \(o(n)\) loss. Let \(a\) be its multiplicity and \(\alpha=a/n\).

| Range | Fixed bound/reference |
|---|---|
| \(\alpha\ge c/2\) | One-layer proof; shifted Lev, two disjoint exterior residue omissions and a pure rational small-index quotient certificate. |
| \(c/3\le\alpha\le c/2\) | Two-layer proof; adaptive modulus gap and lifted repeated-sum intervals. |
| \(c/4\le\alpha\le c/3\) | Three-layer proof. |
| \(c/5\le\alpha\le c/4\) | Four-layer proof, including the only narrow cell not covered by the ordinary grid. |
| \(c/17\le\alpha\le c/5\) | Ordinary exact-rational grid, described below. |
| \(0\le\alpha\le c/17\) | Arbitrary-cap rank area and uniform rounding, below. |

## Ordinary grid and the small-multiplicity end

For \(c/(L+1)\le\alpha\le c/L\) define \(z_i=|R(\lfloor cn\rfloor-ia)|/n\) for \(0\le i<L\), where \(R(b)\) contains residues with Apéry minimum \(\le b\). The normalized count is at most \(\sum z_i+O(1/n)\); subsequent layers contain at most one representative each. The enlarged-window Kneser rule gives
\[
 hc-\alpha J\le1+\alpha\ \Longrightarrow\ 
 \sum_{j=1}^h z_{i_j}\le \alpha+o(1),\qquad J=\sum i_j.
\]
Here each integer threshold is decreased by one before applying Kneser, and \(\operatorname{snd}(n)\to\infty\) kills the bounded-fold stabilizer allowance. We may also use \(z_i\le\alpha\), nonnegativity and monotonicity, \(z_i\le c-(i+1)\alpha+O(1/n)\), and the one-target endpoint inequality applied to \(S\cap[a,\lfloor cn\rfloor-ia]\), namely
\[
 z_i\le\max(1/k-\alpha,c-i\alpha-1/k)+O(1/n)\quad(k\ge3).
\]
The grid inserts all relevant tuple breaks and endpoint-line changes for the finite fold ranges in the fixed code. SciPy only proposes nonnegative dual multipliers; exact fractions verify coordinate coverage and the maximum of the affine upper bound at both ends of each cell. The run from fixed source certified **262 cells**, largest verified upper bound **11067/203060 < 3/55**. The only omitted cell in the grid union is \([249/3520,4/55]\) at \(L=4\); the four-layer note provides a direct proof there too.

For \(\alpha\le c/17\), put \(p_j=\min(1,w_j/n)\) for the Apéry minima \(w_j\). This potential is subadditive, \(p_0=0\), and \(p_{n\bmod a}=1\) because that Apéry minimum is \(n+a\). This checks the hypotheses of the arbitrary-cap cyclic rank bound (its equation (3)). In detail, the sum of two sublevel sets whose thresholds total less than 1 contains zero and omits the target; its stabilizer therefore has index not dividing \(n\), hence order at most \(h=a/d_*\). Kneser gives the sorted inequality \(b_{i+j-(h-1)}\le b_i+b_j\) wherever the index is defined. After omitting the first \(h\) sorted values, the cited prefix inequality bounds their remaining first \(k\) costs below by \(k(k+1)/(2(a-h))\). Maximizing the savings gives \(\Phi\le c^2/2+(c-c^2/2)/d_*\), with \(d_*=\min\{d:d\mid a,\ d\nmid n\}\ge\operatorname{snd}(n)\). This is the continuous Apéry area, not the integer count. The separate endpoint rounding bound adds at most \(3a/8+O(1)\) integers for any cap \(c\le1/2\). This rounding bound is independent of the optional special-cap averaging in that note: only half the residues can be present at the cap (target reflection), and the rounding residues themselves are distinct. Thus the normalized upper bound is at most \(c^2/2+3c/(8\cdot17)+o(1)=10921/205700+o(1)<3/55\).

The count on deep-divisibility sequences now matches the all-target lower construction. Such sequences exist by taking growing least common multiples, which proves the first lower limit in (1). The same semigroup reduction and complement identity adds \(1/2-c\) when reflecting to \(1-c\), giving exactly \(1/4\) for the other lower limit. No Lean formalization or award acceptance is claimed.
