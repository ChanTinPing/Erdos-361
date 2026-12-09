# Final central crossing: the exact lower limit at 37/84

Let \(F(n,E)\) be the maximum number of selected integers in \([1,E]\) for which no subset of distinct elements sums to \(n\), and \(f_c(n)=F(n,\lfloor cn\rfloor)\). In the notation of [JSP‑000299 / Erdős Problem 361](https://www.erdosproblems.com/361), the third central crossing is exact:
\[
 \liminf_{n\to\infty}\frac{f_{37/84}(n)}n=\frac3{28},
 \qquad
 \liminf_{n\to\infty}\frac{f_{47/84}(n)}n=\frac16. \tag{1}
\]
In both cases the corresponding limit holds on **every** sequence of integers \(n\to\infty\) whose least nondivisor \(\operatorname{snd}(n)\) tends to infinity. This supplies the last central interval for the lower-limit subquestion of [Matijasevick, Problem 9.3](https://arxiv.org/html/2611.17205v1#S9); it does not determine the general set of subsequential limits or whether that set is finite.

## All multiplicities at the crossing

For the lower bound at \(c=37/84\), all integers strictly above \(n/3\) and at most \(\lfloor cn\rfloor\) avoid the target even with repetitions: any two sum to less than \(n\), and any three sum to more. Their count is \((c-1/3)n+O(1)=(3/28)n+O(1)\) for every \(n\).

For the upper bound use the uniform Roth-to-semigroup transfer, with an \(o(n)\) loss. The competing numerical semigroup has Frobenius number \(n\); adjoining all integers strictly above \(n\) can ensure the latter property without altering the count. Write \(\alpha=a/n\), where \(a\) is its least positive element, and in units of \(3n/28\) write \(\beta=a/(3n/28)\), \(C=37/9\), \(N=28/3\). The goal is a scaled upper bound \(1+o(1)\) whenever \(\operatorname{snd}(n)\to\infty\). The \(L\)-layer range means \(c/(L+1)\le\alpha\le c/L\); a terminal layer consisting just of the zero residue changes the normalized bound by \(O(1/n)\).

| Range | Immutable proof and exact verification |
|---|---|
| \(\alpha\ge c/3\) | Large multiplicity, one and two layers: one-target endpoints and variable Apéry moduli, followed by repeated-sum intervals and parity. If \(a>\lfloor cn\rfloor\), the count is zero. |
| \(c/4\le\alpha\le c/3\) | Analytic three-layer reduction, and the last \(\kappa=3\) case with fixed verifier: 175 boxes, 114 geometrically excluded and 61 verified by rational duals. |
| Four layers, \(C/5\le\beta\le101/117\) or \(1\le\beta\le C/4\) | Outer strips: 20 contiguous quarter-phase cells on each strip, maxima \(17549/17550\) and \(39763/40320\), respectively. |
| Four layers, \(101/117\le\beta\le1\) | Interior four-layer proof and fixed verifier. The finite certificate stages cover 215 coarse cells, 71 refinements, 4 reflected/growth cells and the sparse side of the last 4 boxes (3 at resolution 144, 4 at 288); one additional box is ruled out analytically by its lower \(\beta\). The complementary dense side has a direct four-band proof using forced \(jP\) cores and centered intervals of actual integer sumsets. |
| \(c/8\le\alpha\le c/5\) | Five to seven layers: 39 ordinary cells, 48 aligned-phase cells, and 50+50 cells using physical forbidden subintervals from the true six-layer Lev core. |
| \(c/17\le\alpha\le c/8\) | Ordinary 8–16 layer grid: 240 exact rational cells, maximum \(3/28\) in units of \(n\). |
| \(0\le\alpha\le c/17\) | Arbitrary-cap Apéry rank compression and separate integer rounding: \(c^2/2+3c/(8\cdot17)+o(1)=6401/59976+o(1)<3/28\). |

In the small-multiplicity entry, the rank estimate is \(\Phi\le c^2/2+(c-c^2/2)/d_*\) with \(d_*=\min\{d:d\mid a,\ d\nmid n\}\ge\operatorname{snd}(n)\), not the weaker integral estimate from choosing a single ordinary fold. The clipped normalized Apéry potential is subadditive and the omitted target residue has minimum \(n+a\). The error \(3a/8+O(1)\) is the independent rounding allowance, valid for every \(c\le1/2\). Every other row uses a bounded number of witnesses per inequality, with a uniform \(o(1)\) error from the large index of an aperiodicity obstruction. In particular the certificates use rational upper checks, not an unverified floating-point optimum.

For the outer four-layer strips the rows are precisely the window/endpoint and synchronized physical slices of the five-to-seven-layer proof, with \(t_i=C-i\beta/4\). The window rows are valid over a full closed cell because increasing \(\beta\) lowers the total spent threshold and raises the enlarged target budget; a comparison to a sublevel \(t_k\) is inserted only when the sum of source indices is at least the index \(k\) plus the required offset at the left endpoint. The shifted endpoint bound with target \(n-ja\) is valid even if this target is nonpositive: in that case its maximum term is at least the full unshifted threshold, so the bound is trivial from capacity. When it is positive, adjoining \(j\) copies of \(a\) forbids representing it by a repeated sum. Within each cap layer the physically aligned translated minima are disjoint, as a single residue has only one Apéry minimum.

Consequently every high-divisibility subsequence attains the candidate. Such subsequences exist by taking \(n=\operatorname{lcm}(1,\dots,k)\). This gives the original distinct-sum lower limit. The uniform complement identity adds \(1/2-c=5/84\) at \(1-c\), which gives \(1/6\) at \(47/84\).

## Final interval

For \(3/7\le c\le37/84\), the generators in the open interval \((n/8,n/7)\) give three entire bands \((jn/8,jn/7)\), \(j=1,2,3\), to \(O(1)\) rounding. At most seven generators cannot reach \(n\) and at least eight exceed \(n\), so their total width \(3n/28+O(1)\) is available for every \(n\). Monotonicity and the crossing upper bound make this sharp. For \(37/84\le c\le1/2\), use the one band \((n/3,cn]\), and bound the upper by adding at most one selected element per added available integer. Thus
\[
 \liminf_{n\to\infty}\frac{f_c(n)}n
 =
 \begin{cases}
 3/28 & 3/7\le c\le 37/84,\\[2pt]
 c-1/3 & 37/84\le c\le1/2.
 \end{cases} \tag{2}
\]
These are again actual limits along every least-nondivisor-to-infinity sequence. On \(1/2\le c\le4/7\) substitute \(1-c\) into (2) and add \(c-1/2\). The other two central intervals follow from the crossing at 23/60 and the crossing at 59/140. No Lean formalization or award acceptance is claimed.
