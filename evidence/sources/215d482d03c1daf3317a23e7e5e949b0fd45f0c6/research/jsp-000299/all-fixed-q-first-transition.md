# JSP-000299: exact first transition for every fixed least non-divisor

Write \(F(n,E)\) for the largest cardinality of \(A\subseteq[1,E]\) with no subset of distinct elements summing to \(n\). Fix \(q\ge3\) and restrict to \(\operatorname{snd}(n)=q\). Such a \(q\) is a prime power: otherwise a coprime proper factorization of \(q\) would force \(q\mid n\). Define
\[
m=q-1,\quad h=n/m,\quad H=\lfloor h\rfloor,\quad j_0=n-mH,\quad s=H-E,
\quad K=H-\left\lfloor\frac{n-\binom q2}{q}\right\rfloor .
\tag{1}
\]
Thus \(0\le j_0<m\), and \(s\) may be negative. For \(s\ge0\), put \(C_s=j_0+ms+\binom m2-1\) and \(u_s=\max\{w\ge0:w(w+1)/2\le C_s\}\).

**Theorem.** There exist \(\eta_q>0\) and \(n_q\) such that if \(n\ge n_q\), \(\operatorname{snd}(n)=q\), and \(|E-h|\le\eta_q n\), then \(F(n,E)\) equals the maximum of the applicable values below.

* **High value:** \(K-s+u_s\) if \(s\ge0\), and \(K+u_0\) if \(s<0\).
* **Modular value:** if \(q\) is composite, \(\lfloor E/q\rfloor+q-2\); if \(q\) is prime, \(\lfloor E/q\rfloor+R(q,m)\).
* **Mixed value:** when \(p=q+1\) is prime and \(p\nmid n\), \(\lfloor E/p\rfloor+R(p,q)\).

For the two uses of \(R(d,t)\), set \(b=\max\{x\le E:x\equiv-n\pmod d\}\). Take \(R(d,t)\) to be the largest \(R\ge t\) for which the sum of the \(t\) smallest members of \(\{b,b-d,\ldots,b-d(R-1)\}\) exceeds \(n\), requiring these \(R\) points to be positive. If no such \(R\) exists set \(R(d,t)=t-1\). In formulas a candidate \(R\ge t\) meets the sum condition just when
\[
t b-dtR+d\,t(t+1)/2>n .
\tag{2}
\]
The mixed case has \(R(p,q)\ge q\) throughout the eventual range of the theorem.

For \(q=3\) this recovers the two-sided exact midpoint in the independently reviewed q=3 proof. For instance if \(q=4\) and \(E=n/3\), write \(n=3H\), \(H\equiv2\pmod4\). The high value is \(\lfloor H/4\rfloor+3\), attained by one low point and a top interval; the modular value is \(\lfloor H/4\rfloor+2\); the possible mod-5 mixed value is at most \(\lfloor H/4\rfloor+3\). Thus \(F(n,n/3)=\lfloor n/12\rfloor+3\) eventually. The theorem concerns the first transition \(E/n=1/(q-1)\) and an actual neighborhood of it for each fixed \(q\); it does not assert every fixed-ratio value for \(q\ge4\). There is no new Lean verification.

## 1. Stability: any near-critical avoiding set belongs to one of three types

Work along any sequence \(n\to\infty\), \(E=h+o(h)\), \(|A|\ge h/q-o(h)\). We show that the minimum of the following deficits is \(o(h)\): missing points of the multiples-of-\(q\) type; missing points of a full integer top interval whose limiting endpoints after division by \(h\) are \(1-1/q,1\); or, when the mixed value applies, missing points of its two progressions (multiples of \(p=q+1\) throughout the full host, and the residue \(-n\bmod p\) throughout the same top interval). Intervals with those limiting endpoints all differ by \(o(h)\) integers. For proof it suffices to rule out a subsequence on which every applicable deficit exceeds a positive fraction of \(h\).

**Good core.** Put \(J=2q^2+2\). Keep in \(G\subseteq A\) each midpoint with at least \(J+1\) pairs \(\{x,y\}\subset A\), \(x\ne y\), of that midpoint. For any fixed midpoint the pairs are disjoint. The removed set \(D\) has at most \(J|D|\) internal nonconstant three-term progressions. A constant-rate random sample of \(D\) and deletion of one point per surviving progression yields a three-term-progression-free set of a positive fraction of \(|D|\); choose a sampling rate \(a>0\) so \(a-Ja^3>0\). Roth's theorem gives \(|D|=o(h)\). Any repeated-allowed sum of at most \(J\) elements of \(G\) can be converted to a distinct sum in \(A\): replace two copies of a repeated good value by an endpoint pair unused anywhere in the current sum. At most \(J\) pairs are blocked, and all repeated values at future steps are still good, since replacements introduce fresh values.

Let \(M=\max G\) and \(g=\gcd(G)\le q\) (the latter from \(|G|\ge h/q-o(h)\)). If \(g=q\) we have the modular conclusion. Otherwise \(g\mid n\). Take \(S=\{0\}\cup G/g\), \(L=M/g\), and \(\kappa=\lfloor(L-1)/(|S|-2)\rfloor\le q\). [Lev, *Consecutive integers in high-multiplicity sumsets*, Thm. 2](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) gives the interval \([a_0,JL-a_0]\) in \(JS\), where
\[
a_0=\kappa(2L-2-(\kappa+1)(|S|-2))\le \kappa L .
\]
The right endpoint exceeds \(n/g\), since \(M\ge|G|\) and \(J-q>q(q-1)\). Avoidance after distinctification thus requires \(ga_0>n\). If \(g\ge2\), \(\kappa\le\lfloor q/g\rfloor\le q-2\) for all sufficiently large \(h\), contradicting \(ga_0\le(q-2)M<n\). So \(g=1\); for the same reason only \(\kappa=q-1,q\) remain. For either value
\[
a_0=\kappa(2M-2-(\kappa+1)(|G|-1)),\qquad
\kappa(2-(\kappa+1)/q)=q-1 .
\]
Since \(M\le h+o(h)\) and \(|G|\ge h/q-o(h)\), \(a_0>n=(q-1)h\) forces \(M=h+o(h)\) and \(|G|=h/q+o(h)\).

**Critical doubling.** Put \(B=\{0\}\cup G\). The sets \(mB\) and \(n-mB\) are disjoint, since a collision gives at most \(2m\le J\) terms representing \(n\) after dropping zeros. Their union lies in an interval of length \(n+o(h)\). Thus \(|mB|\le mh/2+o(h)\). Also [Lev's increment theorem, reprinted as Thm. 5, p. 4](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=4) gives
\[
|jB|-|(j-1)B|\ \ge\ \min\{M,j(|B|-2)+1\},\quad 3\le j\le m .
\]
This is \((j/q)h+o(h)\) for each indicated \(j\), as \(j<q\). Subtraction gives \(|2B|\le3h/q+o(h)\), since \(mq/2-\sum_{j=3}^m j=3\) (also for \(m=2\)). If \(|2B|\le3|B|-4\), Freiman's \(3k-4\) theorem would give a progression of length at most \(2|B|-3\), which must have difference 1 because \(0\in B\) and \(\gcd(B)=1\). It cannot span \(M\sim h\). Thus \(|2B|=3|B|-3+a\) with \(0\le a=o(h)\). [Jin, *Freiman's inverse problem with small doubling property*, Theorem 1.4](https://jinr.people.charleston.edu/research/3k-3long.pdf#page=4) gives either a single progression of length at most \(2|B|-1+2a\) (similarly impossible) or two progressions with common difference \(d\) and total size at most \(|B|+a\). They are disjoint by the definition of a bi-arithmetic progression, so they have only \(o(h)\) holes in total. Trim each to its used endpoints and name the part containing 0 first. Both are nonempty or the same single-progression contradiction results.

**Classifying the two progressions.** Their step satisfies \(d\le2q\) eventually by their cardinality \(h/q+o(h)\) and ambient scale \(h\). Pass to a subsequence with \(d\), second-part residue \(c\bmod d\), and \(n\bmod d\) fixed, and with limiting endpoints after division by \(h\) of the form \([0,\alpha]\), \([\beta,\gamma]\). Then
\[
\alpha+\gamma-\beta=d/q,\quad 0\le\alpha\le1,\quad 0\le\beta\le\gamma\le1,\quad \gcd(c,d)=1 .
\tag{3}
\]
The last fact follows because the residues of the two parts are \(0,c\) and \(B\) is coprime. It also permits \(d=1,c=0\).

We use this elementary dense-interval observation: for fixed \(v\ge2\), a progression of step \(d\), residue \(c\) and nondegenerate limiting interval \([a,b]\), with only \(o(h)\) holes, realizes every target with residue \(vc\bmod d\) and limiting height strictly between \(va\) and \(vb\) as a sum of \(v\) distinct terms. Choose the first \(v-2\) terms within \(o(h)\) of the target divided by \(v\). The remaining pair has the correct residue and \(\gg h\) disjoint candidate pairs, only \(o(h)+O(v)\) of them blocked. In using a host which includes 0, remove 0 as one additional hole.

If \(\alpha>0\) and \(d<q\), the first progression can refill \(n\) by itself, since \(d\mid n\), choosing a fixed \(v\) with \(v\alpha>m\). If \(\alpha>0\) and \(\gamma=\beta\), (3) forces \(d\le q\); the remaining possibility \(d=q,\alpha=1\) is the modular type. Suppose \(\alpha>0\), \(\gamma>\beta\), \(d\ge q\). Choose \(\ell\in[0,d-1]\) with \(\ell c\equiv n\bmod d\). Select \(\ell\) distinct second-part terms at heights \(\beta h+o(h)\). The remaining normalized target \(m-\ell\beta\) can be refilled from the first part whenever positive. For \(d=q\), it is positive since \(\ell\le q-1\), \(\beta<1\). For \(d=q+k\), \(k\ge1\), (3) gives
\[
\ell\beta\le (d-1)(2-d/q)=m+k(1-k)/q.
\]
There is just one possible equality \(\ell\beta=m\): \(k=1,\alpha=\gamma=1,\beta=1-1/q,\ell=q\). Then \(c\equiv-n\bmod d\) and \(n\) is a unit modulo \(d=q+1\). If \(q+1\) is composite, it has a prime divisor below \(q\) which divides \(n\), impossible. This is exactly the mixed type.

Finally if \(\alpha=0\), then \(\gamma=1\) since \(M/h\to1\), hence \(d\le q\) and \(\beta=1-d/q\). For \(d=1\) this is the high type. For \(d\ge2\), choose \(v\in[q,q+d-1]\) with \(vc\equiv n\bmod d\). We have
\[
v(1-d/q)\le(q+d-1)(1-d/q)=m-d(d-1)/q<m<v .
\]
The dense-interval observation applied entirely in the second part contradicts avoidance. This finishes stability.

## 2. Exact high type: two separate hole budgets

Assume the top interval is nearly full. The dense-interval observation with \(m\) top terms shows there are no points of \(A\) with limiting normalized height strictly between 0 and \(1-1/q\); such a point's complement falls strictly between the endpoints for \(m\) top summands. Thus partition \(A=U\cup W\) into points \(U\) at least \(h/2\) and lower points \(W\). All \(U\) lie at heights between \((1-1/q)h-o(h)\) and \(h+o(h)\); \(k=|U|\ge h/q-o(h)\); and each \(W\)-point is \(o(h)\) uniformly. In fact \(T=\sum W=o(h)\): otherwise take a low subset first crossing a small fixed \(\delta h\) on a subsequence, with \(0<\delta<m/q\). The overrun is \(o(h)\), and \(n\) minus this subset sum again falls strictly inside the range for \(m\) top terms. This contradicts avoidance.

Reflect the high terms as \(B'=H-U\), which has minimum at least \(s=H-E=o(h)\). The sum of \(q\) distinct reflected terms cannot be \(D=qH-n=H-j_0\), while \(m\) distinct reflected terms cannot sum to \(T-j_0\), as adjoining all \(W\) would yield \(n\).

**First holes.** In \([0,z]\) with \(z\ge0\), if \(t\ge2\) distinct retained points never sum to \(z\), the number \(a\) of holes satisfies
\[
z\le ta+\binom t2-1 .
\tag{4}
\]
Indeed, take the \(t-2\) smallest retained points \(a_1<\cdots<a_{t-2}=u\), sum \(S\), using \(u=-1, S=0\) if \(t=2\). If there are fewer such points, \(z\le a+t-4\) suffices. Otherwise \(u-t+3\) holes lie in \([0,u]\). Distinct pairs larger than \(u\) with sum \(z-S\) give \(\max(0,\lfloor(z-S-2u-1)/2\rfloor)\) disjoint further forced holes. It follows that \(2a\ge z-S-2t+4\). Since \(a_i\le a+i-1\), this yields (4).

Translate the head by \(s\), take \(t=m\), \(z=T-j_0-ms\). If \(z\ge0\), (4) gives at least \(\tau=\max(0,\lceil((T-C_s)/m)\rceil)\) holes in \([s,s+z]\). If \(z<0\), use \(\tau=0\), which is the same formula for all \(s\), with \(C_s=j_0+ms+\binom m2-1\) (possibly negative). This head, when nonempty, ends at \(o(h)\).

**Last holes.** Fix the \(a=q-2\) largest reflected terms, with sum \(S_*\) and smallest \(M\). Here \(M=h/q+o(h)\): the whole reflected set ends no higher than this scale, while \(k\) and \(s\) force at least this scale. The omitted pairs making the \(q\)-term sum \(D\) have both endpoints in \([D-S_*-M+1,M-1]\), so give \(\max(0,\lfloor(S_*+2M-D-1)/2\rfloor)\) more disjoint forced holes. The lower endpoint has height \(h/q+o(h)\), separated from the previous head, and eventually exceeds \(s\). Below or at \(M\) we have \(M-s+a-k\) holes, because precisely \(a-1\) retained points are above \(M\). Subtracting the first holes gives
\[
S_*+2(k+\tau)\le D-2s+2a+2 .
\]
Also \(M\ge s+k+\tau-a\), and the largest terms are distinct, so \(S_*\ge aM+a(a-1)/2\). Combining,
\[
q(k+\tau)\le D-qs+(q-1)(q+2)/2,\qquad k+\tau\le K-s .
\tag{5}
\]
The identity in the last step follows from \((q-1)(q+2)/2=\binom q2+q-1\) and integer rounding.

Write \(w=|W|\), \(T_w=w(w+1)/2\le T\). For \(s\ge0\), \(u_s\ge m-2\); if \(w=u_s+i\), \(i\ge1\), then \(T_w-C_s\ge1+m(i-1)\), proving \(\tau\ge i\). Therefore \(w-\tau\le u_s\). For \(s=-r<0\), note \(m-2\le u_0\le m-1\) since \(\binom m2-1\le C_0<T_m\). For every \(w\),
\[
\left\lceil (T_w-C_0)/m\right\rceil\ge w-u_0 .
\]
For \(w>u_0\) this follows from the same lower increments, and for \(w\le u_0\) use \(C_0<T_{u_0+1}\) and \(T_{u_0+1}-T_w\le m(u_0+1-w)\). Thus \(\tau\ge r+w-u_0\), which in (5) gives the claimed \(K+u_0\).

For equality when \(s\ge0\), take \([1,u_s]\) plus the top interval \([\lfloor(n-\binom q2)/q\rfloor+1,E]\). The low sum is at most \(C_s=o(h)\) along the seam, the top \(m\)-sum is at most \(mE-\binom m2=n-C_s-1\), and the minimum top \(q\)-sum exceeds \(n\). These facts also exclude sums with fewer high terms, since the sum of the largest \(m\) high terms dominates them. For \(s<0\) reuse the construction at \(E=H\). The stated constructions are valid and disjoint whenever \(|E-h|=o(h)\) and \(n\) is large.

## 3. Exact modular and mixed types

For a near-full core of multiples of a fixed \(d\), write \(P=\lfloor E/d\rfloor\) and \(a\) for the number missing. Every integer \(v\) from \(2a+1\) through \(n/d=O_q(P)\) is a sum of distinct available multiples divided by \(d\). For \(v\le P\), use \(\lfloor(v-1)/2\rfloor\) disjoint positive pairs summing to \(v\) plus the singleton \(v\). For \(v>P\), greedily subtract distinct available points in \([P/3,P/2]\) until the remainder is at most \(P\); then it exceeds \(P/2\), so a disjoint pair survives \(o(P)\) holes and the bounded number of points used. The case \(v=0\) is represented by the empty set.

For a nearly full \(q\)-core put \(\sigma=n\bmod q\). Its additive order is the prime below \(q\); hence every nonzero subgroup of \(\mathbb{Z}/q\mathbb{Z}\) contains \(\sigma\). No subset of at most \(q-2\) extras can hit \(\sigma\), since the remaining target is at least \(n-(q-2)E=h-o(h)\) and refill applies. Conversely in any sequence of \(q-1\) nonzero residues, adjoining a term grows the running set of subset sums by at least one unless \(\sigma\) has appeared: no growth means invariance under the nonzero term, implying the subset-sum set containing 0 contains its subgroup. Therefore every \(q-1\) extras, if present, hit \(\sigma\) exactly by taking all \(q-1\).

For \(q\ge4\) any chosen pair among these \(q-1\) residues can be listed first. Its subset-sum set must have size at most three: size four after two steps would give size at least \(q\) by step \(q-2\), before \(\sigma\) may appear. Thus each pair of nonzero residues is equal or opposite. If opposite residues occur with different values, remove that opposite pair from the full target representation, forbidden. Therefore within each group of \(q-1\) extras the residues are all equal, necessarily \(x=-\sigma\). For \(q=3\) the only permitted extra residue is already \(-\sigma\); this gives the same conclusion. If \(q\) is composite, \(q=p^e\), \(e\ge2\), then \(p-1<q-1\) copies of \(x=-\sigma\) hit \(\sigma\), impossible; so there are at most \(q-2\) extras. The baseline \(\lfloor E/q\rfloor+q-2\) is attainable for any \(q\) by choosing \(\sigma-1\) distinct points of residue \(1\), and \(q-\sigma-1\) points of residue \(-1\) (here \(\sigma\in[1,q-1]\)); their subset sums lie modulo \(q\) in the reduction of \([\sigma-q+1,\sigma-1]\), which omits \(\sigma\).

For a mixed type, \(p=q+1\) is prime and all but \(o(h)\) points in the residue \(c=-n\bmod p\) at top heights are present. Any extra residue \(jc\) with \(2\le j\le q\) can be combined with \(q-j\) of these top points at heights \((1-1/q)h+o(h)\), attaining residue \(qc=n\bmod p\). Their combined height is at most \((1+(q-2)(1-1/q))h+o(h)<n\) with linear slack, so refill by the core is possible. Thus all extra points must be in residue \(c\).

It remains to treat the common tail count, with \((d,t)=(q,q-1)\) for prime \(q\), or \((p,q)\) for the mixed type. For \(R\ge t\) extras of the one possible residue, their \(t\) smallest points have sum at most (2)'s left side (achieved by taking the top \(R\) points in the class). If the total size exceeds \(P+R(d,t)\) when the core has \(a\) holes, then \(R\ge R(d,t)+a+1\), so this sum is at most \(n-dta\): the first excluded \(R(d,t)+1\) satisfies (2) with \(\le n\), and every further unit of \(R\) decreases the bound by \(dt\). The top \(R\) points exist here since comparison is only used if \(R\) actual extra points exist. Thus the remainder divided by \(d\) is at least \(ta\); if \(a=0\) it is zero or a positive refundable integer, and if \(a>0,t\ge3\), then \(ta\ge2a+1\). For \(t=2\) (prime \(q=3\)), \(n=2h\), \(h\) integral and \(b\equiv h\bmod3\). Expression (2)'s left side is \(2b-6R+9\) and differs from \(n\) by \(3\bmod6\), improving the remainder to at least \(2a+1\). In all cases this is a contradiction. Equality of the finite bound is realized by the full core and the top \(R(d,t)\) same-residue points when \(R(d,t)\ge t\); any subset hitting the target residue must use at least \(t=d-1\) of them and already exceeds \(n\). In the default modular case use the baseline construction. In the mixed case \(t=q\) and the sum of the highest \(t\) points is \(qh+o(h)>n\), proving the nondefault assertion.

## 4. Scope and uniformity

The three explicit values are unconditional lower bounds wherever their constructions as stated fit the host, in particular for every sufficiently large member of any sequence \(E/h\to1\). They are each at least \(h/q-o(h)\) in that regime; for the modular construction alone this also follows trivially from its multiples. If larger avoiding sets existed along a seam sequence, the stability theorem would put a subsequence into one of the applicable types, and its type-specific upper bound would contradict the corresponding strict excess. Finally, if no fixed \(\eta_q,n_q\) worked, choose counterexamples with \(|E-h|\le n/i\), \(n\ge i\), giving precisely such a forbidden sequence. The theorem is therefore on a genuine fixed-width ratio interval for each fixed \(q\), with constants not made effective here.

**Check of the stated \(q=4\) midpoint example.** Here \(H=4u+2\), \(m=3\), \(j_0=0\), \(K=u+2\), \(u_0=1\). If \(p=5\) is applicable, put \(c_0=H-b\in[0,4]\); formula (2) is \(20R<H-4c_0+50\). Together with \(P=\lfloor H/5\rfloor\), this gives \(P+R<H/4+5/2=u+3\), hence the mixed value is at most \(u+2\). The high value is the largest.
