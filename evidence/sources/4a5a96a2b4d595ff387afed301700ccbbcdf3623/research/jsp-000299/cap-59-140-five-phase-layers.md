# The 59/140 cap: five layers closed by phase and exact positions

This extends the four-layer and early five-layer proof. For \(c=59/140\), five-layer multiplicities now all satisfy the candidate semigroup upper along \(\operatorname{snd}(n)\to\infty\). The only outstanding interval is three-layer \(31/28\le\beta\le37/28\) in the scaled multiplicity \(\beta=10a/n\). This is not yet a proof of the proposed liminf at this cap.

## 1. From failure to exact physical gaps

Use scaled target 10, cap \(C=59/14\), and earliest set \(P=S\cap[a,E-4a]\) with scaled size \(w\) and span \(J_P\). The earlier four-row certificate in the five-layer branch is admissible throughout the remaining interval \(32/39\le\beta\le59/70\) and forces \(w>W=1-7\beta/6\) under a fixed positive excess of \(10K/n\) over 1. Since \(J_P\le C-5\beta+o(1)\), we get \(\beta\le135/161\). Here \(J_P/W<3\), so the difference gcd \(g\le2\). For \(g=2\) the normalized Lev parameter is one and \(12P\) contains the even target: its left endpoint is at most \(2C-4+(20/3)\beta+o(1)\), strictly below 10 because \(g=2\) requires \(2w\le C-5\beta+o(1)\), hence \(\beta\le93/112\). Its right is at least \(12\beta+24w-o(1)>10\). Thus \(g=1\) and the Lev parameter \(\kappa\) is 1 or 2. When \(\kappa=1\) the same \(12P\) estimate already suffices through \(75/91\); its left is then \(\le 13\beta/3+2C-2+o(1)\), with strict margin from \(w>W\), and right at least \(12\beta+12w-o(1)\).

For \(\kappa=1\) or 2 the left endpoint of \(11P\) is below 10, by \(J_P\le C-5\beta\); for \(\kappa=1\) use \((10/3)\beta+2C-2<10\), and for \(\kappa=2\) use \(4C-6-2\beta<10\). The right endpoint of \(12P\) is above 10 by \(12\beta+(12+\kappa(\kappa-1))w>10\). Its left must therefore be at least 10, while the \(11P\) right must be at most 10 (limiting inequalities). Consequently
\[
 J_\ell=\max\left(\kappa W,\frac{10-12\beta+\kappa(\kappa+1)W}{2\kappa}\right)
 \ \le J_P\le\
 J_u=\min\left(C-5\beta,\frac{10-11\beta-\kappa(\kappa+1)W}{11-2\kappa}\right).
\]
If \(J_\ell>J_u\) the cell is already impossible. The assumption \(\kappa=2\) also implies \(\beta\le93/112\). A normalized full interval (when applicable) has direct exact sumset intervals and fits the \(\kappa=1\) case. In what follows set \(B_u=2\kappa J_u-\kappa(\kappa+1)W\). The usual [Lev interval formula](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) guarantees that \(kP\), for \(2\kappa\le k\le11\), contains an interval spanning at least
\[
 [\,k\beta+B_u,\ k\beta+(k-2\kappa)J_\ell+\kappa(\kappa+1)W\,],
\]
when these endpoints are in order, up to \(o(1)\) endpoint errors. Thus \(kP+jb\) forbids corresponding physical intervals of selected points \(b\) for each \(1\le j\le12\); also \(P\) itself has no points above \(\beta+J_u\). These are restrictions on physical positions, not assumptions of uniformity of the Apéry profile.

## 2. Refine each original layer into four phases

Use \(M=4\) and thresholds \(t_i=C-i\beta/M\). Let \(z_i=10|R(E-\lfloor ia/M\rfloor)|/n\), where \(R\) is the Apéry sublevel modulo \(a\). Roundings here and below affect equality only by \(O(1/n)\) for this finite family. Once \(t_i\le\beta\), the coordinate is \(o(1)\) because only residue zero can be present below the multiplicity. The target count is \(\sum_{\ell\ge0}z_{\ell M}+o(1)\). The following physical constraints use the same-phase observation from the adjacent seat: subtracting two full Apéry tail counts proves
\[
 \sum_{\ell\ge0}\bigl(z_{i+\ell M}-z_{i+1+\ell M}\bigr)
 \le \left|(t_{i+1},t_i]\setminus(\text{forbidden union})\right|+o(1).
\]
Equivalently the residue minima in the differences all lie in the same translated residue arc, and their translated integer positions contribute precisely to that physical slice. This combines all translated phases in one bound, rather than allowing each to spend the full physical width separately. If the last lower cutoff is below the multiplicity, clipping to \(\beta\) is harmless. Nonnegativity, monotonicity and \(z_i\le\min(\beta,t_i-\beta)+o(1)\) are also valid.

Kneser gives the enlarged-window inequalities \(\sum_j z_{i_j}\le\beta+o(1)\) whenever \(hC-(\beta/M)\sum_j i_j\le10+\beta\), with \(h\) the tuple arity. For \(t_i+t_j\le t_s\), it also gives \(z_i+z_j\le z_s+o(1)\): the two-layer sum is included in the \(s\)-sublevel by addition, and any period of this sum has index at least \(\operatorname{snd}(n)\) since its total threshold is below 10 and the target residue is omitted. These remain valid at equality by decreasing nonzero integer cutoffs by one, with bounded error.

## 3. Exact finite check

The fixed checker partitions \(\beta\) at switches of the affine span envelopes, then at every order crossing of the forbidden interval endpoints, physical phase cuts and multiplicity. It computes the corresponding affine union-complement lengths exactly. A tuple is used only after checking its admissibility at the left endpoint, which implies admissibility on the whole cell; the search need not enumerate all tuples, because it only seeks sufficient nonnegative combinations. SciPy and numerical separation suggest rows and multipliers. Then exact fractions verify coefficient coverage of the objective and compute the maximum affine bound at both endpoints. Small negative coefficients on nonobjective coordinates are paid separately using \(0\le z_i\le \beta\) bounded by the right endpoint. There are no unverified floating-point inequalities in the proof.

The verification is **PASS 378 exact phase cells for \(\kappa=1\) (max \(312499/318150<1\)) and 142 for \(\kappa=2\) (max \(248379/285131<1\))**, in units \(n/10\). This is an interval partition with exact coverage, not a test of selected values. In conjunction with the earlier branch proofs, it leaves only the three-layer \([31/28,37/28]\) interval of the \(59/140\) cap. No Lean verification is claimed.
