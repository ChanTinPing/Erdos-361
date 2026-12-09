# Cap 37/84: the final three-layer range by actual semigroup moduli

For numerical semigroups of Frobenius number \(n\) along \(\operatorname{snd}(n)\to\infty\), the candidate upper bound \((3/28+o(1))n\) at cap \(c=37/84\) now holds throughout the three-layer band. The earlier large-multiplicity analysis leaves only the following branch, with scaled units \(3n/28\):
\[
 N=28/3,\quad C=37/9,\quad 10/9\le\beta=a/(3n/28)\le32/27,
\]
where \(P=S\cap[a,\lfloor cn\rfloor-2a]\) has difference gcd 1 and shifted Lev parameter \(\kappa=3\). A fixed positive excess forces \(w=|P|/(3n/28)>4/3-\beta\) and a nonempty high part of \(P\) above \(3/2\). We prove there is no such branch.

## 1. Modulus intervals and an exact finite box domain

The adjustable-modulus argument gives no positive selected point in \([D,3]\), \(D=(N-3\beta)/2\). In addition,
\[
 S\cap[3/2,8/5]=\varnothing
 \tag{1}
\]
in scaled units (as throughout, interval boundaries can have harmless \(O(1/n)\) rounding without weakening a fixed excess contradiction). Indeed if such a genuine selected point \(\gamma\) is used as modulus, there are at most two substantial layers because \(\beta+2\gamma\ge C\). On these two residue fractions \((x,y)\), the enlarged-window row \((2,1)\) is available from \(\gamma=3/2\); \((0,4)\) is available from \(64/45<3/2\). Weights \(1/2,1/8\) give \(x+y\le5/8+o(1)\); multiplying by \(\gamma\) bounds the count by \(1+o(1)\).

Write \(m=\max P/(3n/28)\), \(L_P=m-\beta\). The high part of \(P\) and (1) force \(m\ge8/5\). Closure with the gap gives \(m\le D-\beta\), hence \(m\le17/9\). The physical cutoff also gives \(m\le C-2\beta\). For \(\kappa=3\), \(L_P\ge3w-o(1)\), so \(m\ge4-2\beta-o(1)\). The shifted seven-fold [Lev interval](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) has right endpoint \(7\beta+L_P+12w+o(1)\ge7\beta+15w+o(1)>N\). Its left must therefore be at least \(N-o(1)\), i.e.
\[
 7\beta+6L_P-12w\ge N-o(1),\qquad
 m\ge (N+16-13\beta)/6-o(1).
 \tag{2}
\]
All these inequalities are necessary for any limiting excess sequence. We cover the rectangle \([10/9,32/27]\times[8/5,17/9]\) of \((\beta,m)\) by the closed width-\(1/84\) coordinate boxes meeting it. In a box \([a_0,a_1]\times[m_0,m_1]\), \(w\ge W=4/3-a_1\). Any box ruled out by the strict endpoint bounds from (2) and the upper bounds on \(m\) needs no optimization.

## 2. A single prefix with multiple genuine moduli

Use the same exact prefix framework as the 59/140 box checker. At thresholds \(t_i=C-i/84\), let \(K_i=|S\cap[1,t_i(3n/28)]|/(3n/28)\). These are nonnegative, at most \(C\), nonincreasing, and zero up to negligible rounding when \(t_i<a_0\). To bound \(K_i-K_{i+1}\), use the physical slice length minus the actual forbidden subset in it. The gaps \([D(a_0),3]\) and \([3/2,8/5]\) apply on the whole box. Any affine preimage of these intervals under \(x\mapsto i x+j\beta+k m\), with positive integer \(i\) and nonnegative integer \(j,k\), is also forbidden, because its image would be a true selected point. Use the common intersection of this preimage over the box, computed as \([(U-ja_0-km_0)/i,(V-ja_1-km_1)/i]\) for a known forbidden interval \([U,V]\). Union these proved intervals before deducting length. There are no points above \(m\) and at or below \(C-2\beta\), by the definition of \(m\). The early prefix at \(C-2a_0\) has scaled size at least \(W\).

For each genuinely selected modulus \(b\in\{\beta,m,2\beta,\beta+m,2m,3\beta\}\), use its containing interval \([l,r]\) in the box (when \(l<C\)). All endpoints are multiples of \(1/84\). The actual residue sublevel size modulo that modulus at \(t\) is \(K(t)-K(t-b)+o(1)\), by translation along \(b\)-progressions. Thus it lies between \(K(t)-K(t-l)\) and \(K(t)-K(t-r)\), up to rounding. The true residue sublevel size is nondecreasing in \(t\), so we may compare the lower estimate at \(t_{i+1}\) to the upper estimate at \(t_i\). Also, for any tuple of these thresholds with sum at most \(N+l\), the sum of the corresponding lower estimates is at most \(r+o(1)\) by the standard enlarged-window Kneser rule. Its stabilizer has index at least \(\operatorname{snd}(n)\), since the residue sum contains zero and omits \(n\bmod b\). This provides verifiable linear constraints on the *same* prefix for several genuine moduli, rather than pretending the residue distributions for different moduli agree.

The fixed checker separates violated Kneser rows numerically, but checks exact admissibility and uses only nonnegative rational dual weights to prove \(K_0\le1+o(1)\) on every nonempty box. Any small negative coefficient on a nontarget prefix is paid using \(K_i\le C\); the target coefficient is scaled to at least 1. All coefficients, coverage and the final bound are checked with exact fractions. **Immutable-source replay: PASS, all 175 boxes (114 exact geometric exclusions, 61 nonnegative rational upper certificates), largest certified bound (4703/4704<1).**

This eliminates every possible fixed excess in the three-layer band. Together with the other fixed components only the four-layer band still needs a full certificate for the complete exact \(37/84\) lower limit. No Lean formalization is claimed.
