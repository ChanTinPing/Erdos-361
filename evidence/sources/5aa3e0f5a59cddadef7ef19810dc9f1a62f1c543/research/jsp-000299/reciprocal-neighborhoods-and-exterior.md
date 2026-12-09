# JSP-000299: reciprocal neighborhoods, exact interior prime bands, and a strict envelope gap

This is a sequel to the exact first transition. It uses the same \(F(n,E)\) and tail function \(R(d,t)\) as that note. No Lean formalization or all-ratio formula is claimed. The published [Matijasevick preprint §9](https://arxiv.org/html/2611.17205v1#S9) asks, among other things, about fixed ratios outside its proved classes; its first-order results are not the finite exact statements here.

## A. Every reciprocal seam under the corresponding divisibility

Fix \(m\ge2\), put \(Q=m+1\), and restrict to positive integers \(n\) divisible by every integer \(1,\ldots,m\) (there is no upper restriction on \(\mathrm{snd}(n)\)). Put \(h=n/m\). There are constants \(\eta_m>0,n_m\) such that for \(n\ge n_m\), \(|E-h|\le\eta_m n\), the exact value is the maximum of the following applicable values:

* the **high value** of the earlier theorem with its parameter \(q\) replaced by \(Q\);
* the **modular value** there with \(q=Q\), only when \(Q\nmid n\);
* the **mixed value** there with \(p=Q+1=m+2\), only when \(p\) is prime and \(p\nmid n\).

Indeed the stability proof of the earlier theorem, with \(Q\) replacing \(q\), uses only that every \(g<Q\) divides \(n\). In the only two places where it obtains a nearly full \(Q\)-core (the initial \(g=Q\) case, or the two-progression case with first width 1 and second width 0), if \(Q\mid n\) its elementary dense refill gives the forbidden representation of \(n/Q\) in that core. Otherwise \(\mathrm{snd}(n)=Q\), so the earlier modular proof applies verbatim. The mixed exception still forces the unit condition modulo \(p\); if \(p\) is composite it has a proper prime divisor \(\le m\) which divides \(n\). The remaining two finite-type upper bounds and their constructions use no additional divisibility. Uniformity follows by the same sequence argument.

For example **every** sufficiently large even \(n\) has \(F(n,n/2)=\lfloor n/6\rfloor+2\) if \(3\nmid n\), or \(n/6+1\) if \(3\mid n\). In the latter case only the high type applies (\(m=2,Q=3,p=4\)). This strengthens the first-order even midpoint previously furnished by Alon (and [Matijasevick Cor. 1.6](https://arxiv.org/html/2611.17205v1#S1.SS3)).

## B. Uniform inside a non-reciprocal band: equality and strict gap

Fix \(k\ge2\) and a compact interval \(I\subset(k-1,k)\). For integers \(n,E\) with \(n\) divisible by every \(1,\ldots,k\) and \(t=n/E\in I\), write
\[
e(t)=\frac{2k-t}{k(k+1)},\qquad U(n,E)=e(t)E.
\tag{1}
\]
As \(n\to\infty\), the following are uniform in \(t\in I\).

1. If \(p=k+1\) is prime and \(p\nmid n\), then
\[
F(n,E)=\left\lfloor E/p\right\rfloor+R(p,k)
\tag{2}
\]
for all sufficiently large \(n\), where \(R\) is the same highest-single-residue tail count as in the preceding first-transition theorem. It is nondefault in this range.
2. In every other case there is \(\epsilon_{k,I}>0\) such that
\[
F(n,E)\le U(n,E)-\epsilon_{k,I} E
\tag{3}
\]
for all sufficiently large \(n\) in this alternative.

For a prime \(\mathrm{snd}(n)=p\ge5\), (2) gives the exact finite formula at each fixed \(c\in(1/(p-1),1/(p-2))\) on the lower side \(E/n=c\), uniformly on compact subintervals. The old upper envelope was sharp to first order there, but the earlier construction did not give the exact distinct rounding. For composite \(\mathrm{snd}(n)=q\), (3) shows a strict loss from that envelope in this whole first exterior band, not just failure of one construction. For fixed \(q\) and more exterior bands \(1/k<E/n<1/(k-1)\) with \(k+1<q\), the same strict gap applies independently of whether \(k+1\) is prime. The value in the strict-gap cases remains open.

### B.1. Structure forced by near-saturation

Assume a sequence of avoiding sets \(|A|\ge(e(t)-o(1))E\), pass to a subsequence with \(t\to t_*\in I\), and write \(e=e(t_*)\). Then \(1/(k+1)<e<1/k\). Form a good core \(G\) by the earlier Roth distinctification proof with any fixed budget \(J>2(k+1)^2\), so \(|A\setminus G|=o(E)\), and sums of at most \(J\) may be distinctified. Let \(M=\max G\), \(g=\gcd G\le k\) (by the size and \(e>1/(k+1)\)). Thus \(g\mid n\). In the normalized set \(S=\{0\}\cup G/g\), the Lev interval parameter is \(\kappa\le k\); if \(g>1\), it is at most \(\lfloor k/2\rfloor\le k-1\). The upper endpoint of the \(JS\)-interval exceeds \(n/g\) as before since \(J-k>k(k+1)\) and \(M\ge |G|\). The lower endpoint is at most \(\kappa M/g\), so any \(\kappa\le k-1\) would represent the target (\(n>(k-1)E\)). Hence \(g=1,\kappa=k\), and avoidance forces
\[
k\big(2M-2-(k+1)(|G|-1)\big)>n.
\]
Since \(e(t)=(2k-t)/(k(k+1))\) and \(M\le E\), this forces \(M/E\to1,\ |G|/E\to e\), and in particular proves the upper envelope to leading order if needed.

Write \(B=\{0\}\cup G\). The sets \(kB,n-kB\) are disjoint by good distinctification. They lie in \([n-kE,kE]\) as \(kE>n\); thus \(|kB|\le(2kE-n+1)/2\). Lev's repeated-sum increment for \(3\le j\le k\) is at least \(\min(M,j(|B|-2)+1)=jeE+o(E)\) since \(ke<1\). In view of \((2k-t_*)/2=k(k+1)e/2\), reverse subtraction gives
\[
|2B|\le3eE+o(E)=3|B|+o(E).
\]
The Freiman and Jin steps from the earlier proof apply: any single covering progression at these small-doubling thresholds must have step 1 and length at most \(2|B|+o(E)<E-o(E)\), impossible. Hence \(B\) nearly fills two disjoint common-difference progressions, the first containing 0. Their step \(d\) is bounded in terms of \(k\), and a subsequence gives fixed residues \(0,c\bmod d\), fixed \(n\bmod d\), and normalized limiting endpoints \([0,\alpha]\), \([\beta,\gamma]\) with
\[
\alpha+\gamma-\beta=de,\qquad \alpha,\gamma\le1,\quad \gcd(c,d)=1.
\tag{4}
\]
All notation and the dense-interval refill for an exact number of distinct terms are as in the earlier proof.

If \(\alpha>0\) and the second width is zero, (4) gives \(d\le k\), so the first part contains enough multiples of \(d\) to fill \(n\), since \(d\mid n\). If both widths are positive, take the least \(\ell\in[0,d-1]\) with \(\ell c\equiv n\bmod d\) and choose that many distinct second-part points close to its lower endpoint. If \(\ell\beta<t_*\), the positive remainder with residue zero is filled from the first part. For \(d\le k\), \(\ell\beta\le k-1<t_*\). For \(d\ge k+1\),
\[
\ell\beta\le (d-1)(2-de).
\]
At \(d=k+1\) the right side is exactly \(t_*\); at \(d=k+2\) it is \(t_*-2(1-t_*/k)<t_*\); and as a function of real \(d\) it decreases for \(d\ge k+2\), because \(e>1/(k+1)\). Thus the only possibility not already refilled is
\[
d=k+1,\quad\alpha=\gamma=1,\quad\beta=t_*/k,\quad \ell=k,\quad c\equiv-n\bmod d .
\tag{5}
\]
In particular \(n\) is a unit modulo \(k+1\). If \(k+1\) is composite it has a prime divisor \(\le k\) that divides \(n\), impossible.

If instead \(\alpha=0\), then \(\gamma=1\) by \(M/E\to1\) and \(\beta=1-de\), with \(d\le k\) by (4). Choose \(v\in[k,k+d-1]\) with \(vc\equiv n\bmod d\); then \(v>t_*\), and \(v(1-de)<t_*\). For the latter claim the upper bound \((k+d-1)(1-d e(t))-t\) is affine in \(t\); at \(t=k-1\) it equals \(-d(d-1)/k\), at \(t=k\) it equals \(-(k+(d-1)^2)/(k+1)\), hence is strictly negative in the interior including \(d=1\). Refill using \(v\) distinct terms in the second progression contradicts avoidance.

This proves every nearly saturating sequence is eventually of the prime unit class after subsequences, with the structure (5). If (3) were false, a sequence in the other class with ratio approaching the envelope would contradict exactly this result. Its positive gap is uniform on \(I\) by compactness.

### B.2. Finite exactness in the prime case

In the prime unit class \(p=k+1\), take all multiples of \(p\) and the highest \(R(p,k)\) points of residue \(c=-n\bmod p\). Since the first residue-hitting number of extras is \(k\) and their \(k\) smallest sum above \(n\), this avoids \(n\). Formula (2) in the earlier note gives cardinality \(e(t)E+O_k(1)\) uniformly in the compact band: the tail count has leading term \((E-n/k)/p\), positive by \(t<k\), and the multiples add \(E/p\).

Thus if an extremizer exceeded the construction, take a sequence of such counterexamples and apply B.1. It leaves a nearly full multiple core and many extras of residue \(c\) near the lower endpoint \(n/k\). Any other nonzero residue \(jc\), \(2\le j\le k\), combines with \(k-j\) of those points to reach the target residue, with total normalized size at most \(1+(k-2)t_*/k<t_*\) (since \(t_*>k-1\ge k/2\)). The remaining linear-sized multiple is filled by the core, contradiction. Hence all extras have residue \(c\). If the core is missing \(a\) points, exceeding the construction requires at least \(R(p,k)+a+1\) extras. Their \(k\) smallest have total at most \(n-pka\) by the decreasing cap arithmetic of the earlier theorem. The remainder after division by \(p\) is zero or at least \(2a+1\), hence refundable, exactly as there: for \(k\ge3\), \(ka\ge2a+1\) if \(a>0\); for \(k=2,p=3\), the sum of the comparison top two differs from even \(n\) by \(3\bmod6\). This excludes every such sequence and proves the eventual uniform finite formula (2).

The gap in (3) does not itself supply the new sharp leading coefficient. In particular this does not close the deep non-reciprocal intervals or the earlier problem's full high-divisibility limit-set question.
