# The 59/140 cap: low three-layer band via two true moduli

This continues the five-layer closure, which left a three-layer gap at \(\beta\in[31/28,37/28]\). The low band here is \(31/28\le\beta\le17/14\). Work in scaled units \(n/10\), so \(\beta=10a/n,\ C=59/14,\ N=10\); \(F(t)\) in this note is the scaled physical head count of a numerical semigroup \(S\) of Frobenius number \(n\). We bound this on every sequence \(\operatorname{snd}(n)\to\infty\). All assertions in real scaled variables can be interpreted in a subsequential limit with fixed positive excess \(F(C)>1\). Rounding errors \(o(1)\) are uniform for the bounded finite certificates used.

The sub-band \([31/28,7/6]\) is covered independently by the eight-phase verifier: its 51 consecutive exact cells, maximum 1, use physical same-phase capacities without additional forbidden intervals. The verification uses the profile \(z_i=10|R(E-\lfloor ia/8\rfloor)|/n\) and the same argument as in the five-layer proof.

## 1. Restrict the maximum of the earliest set

Now \(7/6\le\beta\le17/14\). Let \(P=S\cap[a,E-2a]\), \(\mu\) its scaled maximum, \(w\) its scaled size, and \(J\) its scaled span. The sixteen-phase early-mass checker adds the assumed inequality \(\sum_{\ell}z_{16\ell}\ge1\), puts objective \(-z_{32}\), and proves \(w\ge W=9616/71225>2/15\) over 79 exact cells. Here the earliest sublevel counts \(P\) up to \(O(1)\) points, since the next layer is at or below the multiplicity.

If \(\mu\le(C-\beta)/2\), then \(J\le(C-3\beta)/2\le5/14<3w\), so the difference gcd \(g\) of \(P\) is at most 2, with normalized Lev parameter \(\kappa\le2\) for \(g=1\), \(\kappa=1\) for \(g=2\) (a full normalized interval is immediate). We use [Lev Theorem 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) after subtracting \(a\) and dividing by \(g\). The \(k\)-fold interval in class \(ka\bmod g\) then runs from \(k\beta+B\) to \(k\beta+kJ-B\), with \(B=\kappa(2J-g(\kappa+1)w)+o(1)\) and \(J\ge gw-o(1)\).
- \(g=2\): \(8P\) lies in the even class and its ends are at most \(6\beta+2\mu-4w+o(1)\) and at least \(8\beta+16w-o(1)\), respectively. The first is \(<10\), the second \(>10\), since \(\mu\le32/21\), \(w>2/15\). All sufficiently deep targets are even.
- \(g=1\): \(8P\) has right endpoint at least \(8\beta+8w-o(1)>10\). If its left is at least 10, solve \(8\beta+B\ge10\) for a lower bound on \(J\) and substitute in the \(7P\) right endpoint. For \(\kappa=1,2\) the resulting lower bounds are \(25-13\beta+7w\) and \(15/2+\beta+21w/2\), both \(>10\). The \(7P\) left is below 10, since \(B\le\kappa J+o(1)\) by definition of \(\kappa\), and \(7\beta+2J\le C+4\beta<10\). This is again impossible.

For \((C-\beta)/2\le\mu\le 8/5\), use the actual selected point of value \(\mu\) as a new modulus. Only two nontrivial layers are needed because \(C-2\mu\le\beta\). The two ordinary rows \((2,1)/2+(0,4)/8\) apply (their lower requirements are \(37/28,48/35\), both below \((C-\beta)/2\)); they bound the scaled count by \(5\mu/8+o(1)\le1+o(1)\). Thus only \(8/5\le\mu\le C-2\beta\le79/42\) need consideration.

## 2. Six actual periods, one physical prefix function

For any positive selected modulus \(m\in S\), let \(A_m(t)\) be the scaled cardinality of its Apéry sublevel at physical cutoff \(t\). The exact progressions modulo \(m\) give the identity
\[
 A_m(t)=F(t)-F(t-m)+o(1).
\]
The \(o(1)\) allows the treatment of residue zero and scaling/floors. This identity applies at once to \(m=\beta,\mu,2\beta,\beta+\mu,2\mu,3\beta\): these all represent actual \(S\)-members. We can therefore use all six moduli on the **same** physical prefix function, not independent profiles. The important constraints are:

* \(F\) is nondecreasing, has slope at most 1 in the limiting physical scale, and is zero below the minimum.
* Each \(A_m\) is nondecreasing with \(0\le A_m\le m+o(1)\). A box \(m\in[m_0,m_1]\) gives necessary comparison
\[
 F(t_0)-F(t_0-m_0)\le F(t_1)-F(t_1-m_1)+o(1)\quad(t_0\le t_1)
\]
by placing the genuine sublevels between these two approximations.
* For each tuple of nonnegative thresholds with total at most \(N+m_0\),
\[
 \sum_j\bigl(F(t_j)-F(t_j-m_0)\bigr)\le m_1+o(1).
\]
Indeed each difference is bounded by the true \(A_m(t_j)+o(1)\); enlarged-window Kneser modulo the actual \(m\) gives \(\sum A_m(t_j)\le m+o(1)\). It is not needed that \(m_0\) or \(m_1\) itself correspond to an actual member. In the equality case, decreasing the integer cutoffs by one makes the real residue-sum total strictly below \(n+m\) while paying only \(O(1/n)\).
* In a box \(\beta\in[\beta_0,\beta_1],\ \mu\in[\mu_0,\mu_1]\), the early count is bounded by \(F(C-2\beta_0)\ge W\) under the assumed excess, and no physical points occur strictly between \(\mu_1\) and \(C-2\beta_1\) if this interval is nonempty. The latter condition follows from the actual maximum of \(P\). Also \(\mu\le C-2\beta\) and \(w\le\mu-\beta+o(1)\); inconsistent boxes can be immediately removed.

The per-box checker places an equally spaced grid \(t_i=C-i/H\) at each fixed box, with both endpoints of each modulus a grid multiple. Thus \(F(t_i-m_0)\) and \(F(t_i-m_1)\) refer to exact grid coordinates. At every box the numerical separator only proposes tuple constraints; the code checks exact physical threshold admissibility before adding each. Its final dual uses nonnegative exact fractional weights, checks all objective coefficients, and pays rounding spill of any negative coefficient using \(0\le F(t_i)\le C\). The exact right-hand side must be at most 1.

The finite coverage wrapper tiles the outer rectangle with \(H=84\), using all four subrectangles with \(H=168\) whenever a coarse cell is marked for refinement. The claimed \(59/140\) cap still requires the remaining middle three-layer band above \(17/14\), independent of this low-band proof. No Lean verification is claimed.
