# Dense four-band closure at the 37/84 cap
This is an analytic branch for JSP-000299/Erdős #361. It complements the companion \(37/84\) box certificates; it is not an upper bound for a different cap or an assertion about the complete accumulation spectrum.

Scale positions and counts by \(3n/28\), so the target is \(N=28/3\) and the cap tends to \(C=37/9\). Work with additive semigroups \(S\subseteq\mathbb N_0\) with \(n\notin S\), on a putative sequence of fixed positive excess over \(3n/28\); take limits of the bounded normalized parameters. Let \(\beta\) denote the scaled minimum positive element \(a\), and \(P=S\cap[a,\lfloor(37/84)n\rfloor-3a]\); let \(w,M\) denote its limiting mass and maximum. This branch assumes the low-only region from the box cover, with \(97/105\le\beta\le17/18\), \(M\le22/21\), and \(\ell=M-\beta<2w\) with fixed slack. (The same argument works whenever the two orientations of \(9P,10P\) below hold and the band cover remains valid.) The integer span less than twice the cardinality implies difference gcd and Lev parameter one. From [Lev's Theorem 2, PDF p. 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2), for every fixed \(j\ge3\) the \(j\)-fold sumset has an integer interval with scaled endpoints \(j\beta+2\Delta+o(1),jM-2\Delta+o(1)\), where \(\Delta=M-\beta-w\ge0\) is the early hole mass. Indeed for \(\kappa=1\) the interval starts \(2\operatorname{diam}(P)-2|P|+O(1)\) above the unshifted origin, with the symmetric right loss; if the span is already full the assertion is immediate.

For the low boxes, \(9\beta+2\Delta<N<10M-2\Delta\) with fixed margin. In fact \(9\beta+2\Delta=7\beta+2M-2w\le7(17/18)+2(22/21)<N\), whereas \(10M-2\Delta=8M+2\beta+2w\) is strictly above \(N\) as \(M\ge\beta+w,\ w>1-\beta\) and \(\beta<1\); at the limit \(\beta\le17/18\) and \(8M+2\beta+2w\ge8+2=N+2/3\). Avoidance of \(n\) yields
\[
 9M-2\Delta\le N\le10\beta+2\Delta. \tag{1}
\]
Set \(\beta_* =N/10=14/15,\ M_*=N/9=28/27,\ w_*=M_*-\beta_*=14/135\).
Center the interval of length \(w\) in \(P\)'s span. Introduce its inward endpoint deviations
\[
 u=\beta+\Delta/2-\beta_*,\qquad
 v=M_*-(M-\Delta/2),\qquad
 \varepsilon=w_*-w=u+v .
\]
By (1), \(u\ge3\Delta/10,\ v\ge5\Delta/18\), so \(0\le\Delta\le45\varepsilon/26\).

**Claim.** If \(w\ge w_*-1/110\), the scaled count cannot exceed 1.

For \(j=6,7,8\) the interval \([N-jM+2\Delta,N-j\beta-2\Delta]\) contains no selected element in its strict interior: adding that element to \(jP\) would reach the target. It follows that all selected points, apart from \(o(n)\) endpoints, lie in the four bands
\[
\begin{aligned}
B_1&=[\beta,M],\\
B_2&=[N-8\beta-2\Delta,N-7M+2\Delta],\\
B_3&=[N-7\beta-2\Delta,N-6M+2\Delta],\\
B_4&=[N-6\beta-2\Delta,C].
\end{aligned}\tag{2}
\]
For the first band, its right end is \(M\) by definition of \(P\), and the first forbidden interval begins below the earliest-prefix cutoff \(C-3\beta\): it starts at most \(M_*+8\varepsilon+2\Delta<1.15\), while that cutoff is greater than \(1.28\). The first gap also ends above the cutoff, since \(N-C-5\beta-2\Delta>0\) from \(\beta\le17/18\) and \(\Delta\le45/(26\cdot110)\). The intervals and bands stay in their stated order: at \((\beta_*,M_*,\Delta=0)\) the bands are \([j\beta_*,jM_*]\) for \(j=1,2,3\) and \([4\beta_*,C]\); each endpoint perturbs by less than \(0.11\), much smaller than half every intervening gap; the last three widths are in fact no smaller, as shown below. The first band has width at least \(w_*-1/110>0.094\) and its position is maintained directly by its endpoints.

The sum of the four widths is
\[
 C-N+20\beta-12M+10\Delta=1+20u+12v-6\Delta\le 1+20\varepsilon .
\]
Let \(A_j\) denote selected points in band \(B_j\), with limiting mass \(w_j\), span \(\ell_j\), and actual holes \(D_j=\ell_j-w_j\). Since total mass is greater than 1, \(\sum D_j\le20\varepsilon\). The widths of \(B_2,B_3,B_4\) are no smaller than at the central parameters: their changes are \(8u+7v-\tfrac72\Delta,\ 7u+6v-\tfrac52\Delta,\ 6u-\Delta\), all nonnegative by (1).

**Mandatory cores and gaps.** Put \(d_L=10\beta+2\Delta-N=10u-3\Delta\) and \(d_R=N+2\Delta-9M=9v-\tfrac52\Delta\), both nonnegative. The outer bands for \(j=2,3\) are exactly \([j\beta-d_L,jM+d_R]\), and the fourth is \([4\beta-d_L,C]\). Each contains the part of \(jP\) below the cap. For \(j\ge3\) its consecutive core is \([j\beta+2\Delta,jM-2\Delta]\) up to \(o(1)\) integer endpoints, by Lev; for \(j=2\) the identical trimming follows by elementary convolution pairing, since \(M-\beta>2\Delta\). For \(j=2,3\), both fringes are within translates \(P+(j-1)a\) and \(P+(j-1)\max P\). Their preimages in \(P\)'s span are disjoint because \(4\Delta\le(90/13)\varepsilon< w\le M-\beta\), so jointly the fringes miss at most \(\Delta+o(1)\) positions. Thus \(w_2\ge2w+\Delta,\ w_3\ge3w+2\Delta\). For the fourth, just count the truncated core: \(w_4\ge\min(C-4\beta-2\Delta,4(M-\beta)-4\Delta)\). These bounds give \(w_1\ge w_*-1/110>0.094\) and \(w_j>0.189\) for all \(j=2,3,4\).

Between the true anchors \(j\beta,jM\) every gap has length at most \(2\Delta+o(1)\) by the cores. The two exterior extensions in \(A_2,A_3\) have lengths \(d_L,d_R\). In \(A_4\) the upward extension beyond \(4M\), if any, is at most \((C-4M)_+\le4\varepsilon\) (if the cap falls inside the span, the last internal gap is still at most \(2\Delta\) by the core). The maximum consecutive gap in any actual selected band is therefore at most \(10\varepsilon+o(1)\), including \(A_1=P\), whose gaps are at most \(\Delta+o(1)\). The minima of the actual bands are at most the nominal lower endpoints plus \(4\varepsilon\) because \(ja\) is available. The maxima for \(j\le3\) are at least the nominal upper endpoints minus \(3\varepsilon\); that of \(A_4\) is at least \(C-4\varepsilon-2\Delta\) by its core.

Center intervals \([L_j,R_j]\) of length \(w_j\) in the **actual** spans. Consider three multisets of slots, with multiplicity vectors \((1,1,2,0)\), \((2,2,1,0)\), \((1,1,1,1)\). For each, seed a consecutive interval by adding the two smallest-hole slots. If they have minima \(s,t\), maxima \(s',t'\), and holes \(D,D'\), their two-set sum contains all integer points between the scaled \(s+t+D+D'+o(1)\) and \(s'+t'-D-D'-o(1)\) whenever the smaller span exceeds \(D+D'\). This is reflection-pair counting in the convolution of two integer intervals; repeated slots also allow repeated summands in the semigroup. The **second-smallest** slot hole is at most \(10\varepsilon\), because:
* for the first multiset two available slots are \(A_1\) and the smaller-hole choice of \(A_2,A_3\);
* for the second two copies of \(A_1\) are available;
* for the third use \(A_1\) and the smallest of the three other holes.
Here \(D_1=\Delta\le45\varepsilon/26\) and \(\sum D_j\le20\varepsilon\). Every mass exceeds \(10\varepsilon\le1/11\). Hence each seed span exceeds the sum of the two holes (its own span is its mass plus its own holes). The pair hole sum is at most \((10+45/26)\varepsilon<0.107\). For distinct band indices the seed length is at least the two masses minus their hole sum, \(>0.094+0.189-0.107=0.176>10\varepsilon\); for repeated \(A_1\) it is at least \(2w_1-2\Delta>0.156\); all other repeated indices have mass \(>0.189\). Thus adding all remaining sets by translates extends the consecutive seed across all their gaps. The resulting interval reaches at least the sum of the centered right endpoints and at most the sum of the centered left endpoints: by choice of pair, \(D+D'\) is at most half the sum of holes over all used slots (at least four).

For the first two multisets the weighted sum of band indices is 9 and the constructed left endpoints are strictly below \(N\), since \(9\beta_*+20\varepsilon+0.107<N\). The right endpoints must therefore be at most \(N\), giving \(R_1+R_2+2R_3\le N\) and \(2R_1+2R_2+R_3\le N\). For the third multiset the constructed right endpoint is strictly above \(N\), since \(6M_*+C-13\varepsilon-2\Delta-0.107>N\). Its left endpoint must thus be at least \(N\), giving \(\sum L_j\ge N\). Together with \(R_4\le C\),
\[
 \sum_j w_j=\sum_j(R_j-L_j)\le \tfrac23N+C-N=C-N/3=1 .
\]
This contradicts the positive excess and proves the claim. No finite-whole-\(n\) assertion is needed.

The reason a purely numerical loose-box argument is poorly conditioned here is genuine geometric equality: take the semigroup generated by the integers strictly in \((n/10,n/9)\). At most nine terms are below \(n\), while ten or more exceed it. The first three complete bands and the fourth truncated band contain \((C-N/3+o(1))\,3n/28\) points at the 37/84 cap.