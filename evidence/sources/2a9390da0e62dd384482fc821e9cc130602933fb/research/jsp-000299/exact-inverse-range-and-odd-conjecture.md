# JSP-000299 / Erdős #361 — exact values and extremizers in the strict inverse range

**Status:** unconditional proof, independent review pending, no new Lean. In [Matijasevick v1](https://arxiv.org/html/2611.17205v1#S9), Conjecture 9.4 asks for the exact answer along sufficiently large odd targets at each fixed \(0<c\le1\). Theorem C proves this and uniqueness if \(c<1\), as one case of an exact formula and extremizer classification for every prime-power least-non-divisor class in its strict lower linear range. Section 3 also gives exact first-exterior prime-class limits, by matching the previous addendum's envelope over full intervals of \(c\).

Notation is as in the base note and the reciprocal-spectrum addendum.

## 1. Exact formula and all extremizers

**Theorem C.** Fix a prime power \(q\ge2\) and a real \(c\) with \(0<c<1/(q-1)\). For every sufficiently large \(n\) with \(\operatorname{snd}(n)=q\), put \(E=\lfloor cn\rfloor\) and let \(\tau\in\{1,\ldots,q-1\}\) be the residue of \(n\) modulo \(q\). Then
\[
 f_c(n)=\lfloor E/q\rfloor+q-2 .
\tag{B1}
\]
Every extremizer consists of all multiples of \(q\) in \([1,E]\) and exactly \(q-2\) nonmultiples. The permissible collections of nonmultiples are exactly those with no subset sum congruent to \(\tau\bmod q\) (the residue sequence may have repetitions even though the integers are distinct).

In particular \(q=2\) means odd \(n\); for each fixed \(0<c<1\), the answer eventually is \(\lfloor\lfloor cn\rfloor/2\rfloor\), and the even elements of \([1,\lfloor cn\rfloor]\) are the unique extremizer. The case \(c=1\) of Conjecture 9.4 was already covered by Matijasevick Theorem 1.1 and makes no uniqueness assertion.

### 1.1. A near-full interval represents bounded positive scales

If \(F\subseteq[1,N]\) omits \(o(N)\) integers, then, for any fixed \(\delta>0\) and \(K>0\), every integer \(u\in[\delta N,KN]\) is a sum of distinct elements of \(F\), for all sufficiently large \(N\). The statement is uniform in \(u\) and in sets with a given \(o(N)\) exceptional bound.

Indeed, while the remainder exceeds \(N\), subtract an unused element of \(F\cap[\lceil N/3\rceil,\lfloor N/2\rfloor]\), a pool of \(N/6-o(N)\) choices. This takes at most \(\lceil3K\rceil+1\) steps; if a step was taken the final remainder \(y\) is \(>N/2\); if not, it is at least \(\delta N\). In either case \(y\le N\). The positive integers less than \(y\) contain \(\lfloor(y-1)/2\rfloor\) disjoint pairs of distinct elements \(x,y-x\). Only \(o(N)+O_K(1)\) pairs can meet a hole or a used element, so a fresh pair represents the remainder. All chosen elements are distinct.

### 1.2. An avoiding set at the threshold has an almost full modular core

Let \(A\subseteq[1,E]\) avoid \(n\) and assume \(|A|\ge\lfloor E/q\rfloor\); any candidate extremizer satisfies this lower bound by taking the multiples of \(q\). Set \(H=2q+2+\lceil4(q+1)/c\rceil\). Use the base note's Roth good core \(G\), losing \(o(E)\) elements, with each surviving middle admitting at least \(H\) good distinct midpoint pairs in the original \(A\). Any sum of at most \(H\) members of \(G\) can therefore be distinctified in \(A\).

Let \(g=\gcd(G)\). Because \(|G|\ge E/q-o(E)>E/(q+1)\) for large \(n\), we have \(g\le q\). Suppose \(g<q\). Then \(g\mid n\), because every positive integer below \(q=\operatorname{snd}(n)\) divides \(n\). Normalize with \(M'=\max G\), \(L=M'/g\), \(B=\{0\}\cup(G/g)\), \(m'=|B|\), and \(y=n/g\). As \(L\le E\) and \(m'-2\ge E/q-o(E)\), for large \(n\) the Lev parameter \(k=\lfloor(L-1)/(m'-2)\rfloor\) is at most \(q\). The endpoint \(gk(L-\rho)\) of the [Lev interval](https://math.haifa.ac.il/seva/Papers/lint.dvi) is at most \((q-1)E\) if \(k<q\), since \(\rho\ge1\) and \(gL=M'\le E\). If \(k=q\), its exact value satisfies
\[
 gk(L-\rho)
 =2qM'-q(q+1)g(|G|-1)-2qg
 \le (q-1)E+o(E).
\tag{B2}
\]
The strict hypothesis \(c<1/(q-1)\) gives \(n-(q-1)E\gg_{c,q}n\), so \(y\) lies at or above the left endpoint. If it is below \(kL\), use Lev Lemma 1(ii)'s single interval; if it is at least \(kL\), pad copies of \(L\) from that interval exactly as in the two earlier notes. Both branches use at most \(H\) terms because \(k\le q\), and \(y/L=n/M'\le n/|G|\le 2(q+1)/c\) for large \(n\) (use \(|G|>E/(q+1)\) and \(E\ge cn/2\)). Dropping zeros, multiplying by \(g\), and distinctifying represents \(n\); contradiction.

Consequently \(g=q\). Let \(N=\lfloor E/q\rfloor\) and \(F=\{x/q:x\in A,\ q\mid x\}\subseteq[1,N]\). All good elements are \(q\)-multiples, so \(F\) omits only \(o(N)\) elements. If \(R\subseteq A\) consists of at most \(q-1\) nonmultiples and its sum is \(\tau\bmod q\), then
\[
 u=(n-\sum_{r\in R}r)/q
\tag{B3}
\]
is an integer at least \((n-(q-1)E)/q\gg_{c,q}N\) and at most \(n/q=O_c(N)\). Section 1.1 represents \(u\) in \(F\). Multiplying by \(q\) gives distinct elements of \(A\) disjoint from \(R\), a contradiction.

### 1.3. A residue bound and an extremal construction

Write \(q=p^a\). Since \(\operatorname{snd}(n)=q\), we have \(v_p(n)=a-1\). Thus \(\tau\) has order \(p\) in the cyclic group \(\mathbb Z/q\mathbb Z\), and belongs to every nonzero subgroup of that group.

For any list \(r_1,\ldots,r_{q-1}\) of nonzero residues (repetitions allowed), define \(S_0=\{0\}\) and \(S_i=S_{i-1}\cup(S_{i-1}+r_i)\), its subset-sum sets. If \(\tau\) has not been hit and \(|S_i|=|S_{i-1}|\), then \(S_{i-1}+r_i=S_{i-1}\); since \(0\in S_{i-1}\), the entire nontrivial subgroup generated by \(r_i\) lies in \(S_{i-1}\), including \(\tau\), a contradiction. Thus every step grows by at least one unless \(\tau\) is hit first. After \(q-1\) steps \(S_{q-1}\) must contain \(\tau\) (otherwise it would have size at least \(q\)). Therefore \(A\) can have at most \(q-2\) nonmultiples by (B3). With at most \(q-2\) of them, every residue-hitting subset is still covered by (B3), so the stated modular restriction is necessary.

Conversely, take all \(q\)-multiples and choose \(\tau-1\) distinct integers congruent to \(1\bmod q\) and \(q-\tau-1\) distinct integers congruent to \(-1\bmod q\), all in \([1,E]\). If \(q=2\) both counts vanish; otherwise the two classes are distinct and there are enough choices for large \(E\). Every subset of the extra elements has a residue represented by an integer in \([\tau-q+1,\tau-1]\), which leaves out \(\tau\) modulo \(q\). The added multiples cannot change this. This attains (B1); cardinality forces all \(q\)-multiples in any extremizer and exactly \(q-2\) extras. The same no-target-residue test suffices for any such collection. This completes the proof.

**Example.** When \(q=4\), \(n\equiv6\pmod {12}\) and \(c<1/3\), the maximum is \(\lfloor\lfloor cn\rfloor/4\rfloor+2\). It is obtained by taking every multiple of 4 and one integer each from residues 1 and 3. The two odd residue classes, not two equal residues, are important when the target residue is 2.

## 2. Relation to the original conjecture and proof status

[Matijasevick's Conjecture 9.4](https://arxiv.org/html/2611.17205v1#S9.SSx4) is one statement for \(q=2\), not the broader original request for \(f_c(n)\) across all \(c\) and all \(n\). This manuscript proves the complete stated odd-target conjecture, including \(c=1\) by the prior theorem. The formula (B1) and classification are stronger extensions for fixed \(q\), but their proof genuinely uses a strict gap \(n-(q-1)E\). It makes no finite exact claim at the boundary \(c=1/(q-1)\) for \(q\ge3\). The proof uses only Roth distinctification (already formalized in Matijasevick's repository), Lev's interval theorem, elementary cyclic subgroup growth and a pairing argument. Those ingredients should not be confused with a verified Lean proof of (B1).

## 3. Matching the envelope over a continuous range of first-exterior prime classes

**Corollary D.** Suppose \(q\ge5\) is prime and \(d=\min(c,1-c)\) lies in \([1/(q-1),1/(q-2)]\). Write \(b=(c-1/2)_+\) and use \(U(d)\) as in the reciprocal-spectrum addendum. Then
\[
 \lim_{\operatorname{snd}(n)=q} f_c(n)/n
 =\limsup_{\operatorname{snd}(n)\ge q} f_c(n)/n
 = b+U(d).
\tag{B4}
\]
For the upper bound, \(k=q-1\) is a maximizing term in \(U(d)\) across this interval, with ties at the endpoints; \(U(d)=(2d-1/(q-1))/q\ge d/q\). Apply the previous envelope.

For the sharp construction when \(\operatorname{snd}(n)=q\), let \(E=\lfloor dn\rfloor\). Generate an additive semigroup \(S\subseteq\mathbb Z_{>0}\) by taking all positive \(q\)-multiples and the integers \(z\in(n/(q-1),E]\) with \(z\equiv-n\bmod q\). A representation of \(n\) would need at least \(q-1\) of the nonmultiple generators, each \(>n/(q-1)\), even allowing repetitions (because the nonzero residue \(n\bmod q\) is invertible). Hence \(n\notin S\). There are at least \((2d-1/(q-1))n/q+O_q(1)=U(d)n+O_q(1)\) elements of \(S\) in \([1,E]\) from the generators alone. For \(c\le1/2\) use \(S\cap[1,\lfloor cn\rfloor]\). For \(c>1/2\), let \(M=\lfloor cn\rfloor\), \(D=n-M\). Take all elements of \(S\) at most \(n/2\), and the integers \(x\in(n/2,M]\) for which \(n-x\notin S\). The complement-selector proof of the previous addendum applies verbatim: at most one upper integer can be used, while a nonempty sum of lower terms remains in \(S\). In the middle pair region exactly one per pair is kept, and the lower region \([1,D-1]\) differs from \([1,E]\) by at most one point (since \(D-1=\lceil dn\rceil-1\)). Thus the lower bound is \(b+U(d)\) in either case. The class \(\operatorname{snd}(n)=q\) is infinite, so it also attains the indicated tail limsup.

For instance at \(c=3/10\) and \(q=5\), the limit along \(\operatorname{snd}(n)=5\) is \(7/100\), not \(c/q=3/50\), and it is the limsup of the entire \(\operatorname{snd}\ge5\) tail. This counterexample to extrapolating the old formula is distinct from the inverse-threshold counterexample; high-divisibility tail limits away from reciprocal endpoints are still unresolved here.
