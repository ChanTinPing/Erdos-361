# Third quarter-to-third crossing: close the two-layer range

Let \(c=67/220,\ \lambda=3/55\). For numerical semigroups \(S\) of Frobenius number \(n\), along every sequence with \(\operatorname{snd}(n)\to\infty\), the multiplicity range
\[
 cn/3\le a\le cn/2
\]
satisfies \(|S\cap[1,\lfloor cn\rfloor]|\le(\lambda+o(1))n\). This is the two-layer portion of the third crossing problem. It complements the separate one-layer proof; the argument here is analytic and uses the adjustable modulus idea from the second crossing.

Scale all positions and counts by \(\lambda n\). Thus \(N=55/3\) is the target, \(C=67/12\) is the cap, \(\beta=a/(\lambda n)\), and the desired count bound is 1. Work under a fixed positive excess and pass to subsequential limits, so all \(o(1)\) disappear and all inequalities drawn from this fixed excess below remain strict. Write \(P=S\cap[a,\lfloor cn\rfloor-a]\), \(U=S\cap(\lfloor cn\rfloor-a,\lfloor cn\rfloor]\), \(w=|P|/(\lambda n)\), \(L_P=(\max P-a)/(\lambda n)\). The set \(P\) is nonempty in the eventual range studied.

## 1. Two-layer bounds and an interval with no selected point

If \(x,y\) are the normalized Apéry layer cardinalities (by \(a\), not by \(\lambda n\)), total scaled count is \(\beta(x+y)+o(1)\), and \(w=\beta y+o(1)\). The first two layers are \(R(E)\) and \(R(E-a)\), where \(E=\lfloor cn\rfloor\). The latter's positive witnesses are injective modulo \(a\) since \(E-a\le2a\), so this layer counts the physical set \(P\), up to bounded rounding. The enlarged Kneser window gives \(p x+q y\le1+o(1)\) whenever \((p+q)C-q\beta\le N+\beta\). For \(\beta\le23/12\) use \((p,q)=(2,2)\); for \(23/12\le\beta\le11/5\), use the weighted sum \([2(1,4)+3(3,1)]/11\). This excludes \(\beta\le11/5\). On the remainder \((3,1)\) always applies, hence
\[
 w>(3-\beta)/2,\qquad \text{total scaled count}\le \beta/3+2w/3.
\tag{1}
\]

Set \(D=(N-4\beta)/3\). There can be no selected point of scaled position \(b\) in \([D,4]\) (end rounding at most \(O(1)\) integer points, which can be avoided using weak limiting inequalities). Indeed its unscaled integer \(b'\in S\) can serve as a new modulus. Truncate the cap further at \(\lfloor(n+b'-1)/4\rfloor\), which is strictly below \(a+b'\) by \(b\ge D\). All positive retained points are injective modulo \(b'\); adjoining zero costs at most one representative. Their fourfold residue sum misses the target, because any witness would sum to \(<n+b'\) and pad with the selected \(b'\) to reach \(n\). The full stabilizer index is at least \(\operatorname{snd}(n)\), yielding a scaled count at most \(b/4+o(1)\) below the truncation. Above it use physical interval capacity. The full bound is
\(\max(b/4,C-N/4)+o(1)\le1+o(1)\), because \(C-N/4=1\).

Throughout the surviving \(\beta\)-range, \(D\le C-\beta<4\), so \(P\subset[\beta,D]\) and \(U\subset[4,C]\) in the scaled notation. If \(\beta\ge55/21=N/7\) then \(D\le\beta\), contradicting (1). The seven-term endpoint bound on \(P\) gives
\[
 w\le\max(N/7-\beta,D-N/7)=\tfrac43(N/7-\beta).
\]
By (1) this pays \(\beta\ge251/105\), since \(8N/63-5\beta/9\le1\) there. We are left with \(11/5\le\beta\le251/105\).

## 2. The remaining \(P\) folds

The difference gcd \(g\) of \(P\) is at most 2: \(D-\beta=(N-7\beta)/3<3(3-\beta)/2\) throughout the remaining interval, so (1) rules out larger step. Put \(h=\beta+L_P\). In the gcd-normalized set, Lev's interval theorem as in the second-crossing proof gives
\[
 [j\beta+B,\ jh-B]\subset jP
 \quad\text{on the residue }ja\bmod g,\qquad
 B=\kappa(2L_P-g(\kappa+1)w),
\tag{2}
\]
for \(j\ge2\kappa\), in normalized limits. Since \(L_P\le D-\beta\) and (1) holds, \(\kappa\le2\) for \(g=1\) and \(\kappa\le1\) for \(g=2\).

* For \(g=1,\kappa=2\), the seven-fold left endpoint is at most \(6\beta+4D-9<N\), and its right endpoint is at least \(7\beta+12w>\beta+18>N\).
* For \(g=1,\kappa=1\), the seven-fold left endpoint is at most \(6\beta+2D-3<N\). Its right endpoint is at least \(7\beta+7w>N\) for \(\beta\ge47/21\). For \(\beta\le47/21\) the eight-fold right endpoint is above \(N\), so avoiding both seven and eight terms forces
\[
 7\beta+5L_P+2w\le N,\qquad 8\beta+2L_P-2w\ge N.
\]
These imply \(7w\le13\beta-3N/2=13\beta-27.5\), contradicting \(7w>7(3-\beta)/2\) throughout this interval.
* For \(g=2\) and \(a\) even, the seven-fold interval is even and its left endpoint is at most \(7\beta+2D-6<N\); its right endpoint is at least \(7\beta+14w>21>N\). For \(g=2,\ a\) odd and \(\beta\le109/48\), the eight-fold interval is even and its left endpoint is strictly below \(8\beta+2D-6\le N\), while its right endpoint is at least \(8\beta+16w>24>N\). In each case the actual \(n\), being even, lies in the interval for large \(n\).

Finally consider \(g=2,\ a\) odd and \(\beta\ge109/48\). The five-fold interval is odd. Its left endpoint is at most \(5\beta+2D-6<N-C\), and its right endpoint is at least \(5\beta+10w>15>N-4\). Any odd member \(b'\) of \(U\) would represent \(n\) using \(5P+b'\), so \(U\) consists only of evens, up to boundary allowances already stated. The four-term endpoint bound in step 2 shows \(|U|/(\lambda n)\le\max(N/4-4,C-N/4)/2=1/2\). The physical step-2 capacity of \(P\) is at most \((D-\beta)/2\le13/32\). Their total is at most \(29/32<1\), the final contradiction.

The finite constants in these tests have fixed slack wherever used; at an adjoining equality the fixed size excess supplies the needed strict margin. The result is only for two Apéry layers at this cap, not yet a statement for all multiplicities, the corresponding limsup, or all caps.
