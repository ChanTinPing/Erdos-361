# JSP-000299 / Erdős #361 — linear sharp-range bounds and exact limit spectra

**Status:** unconditional manuscript, no Lean for these new results, independent check pending. This extends a recent preprint, not a first proof of irregularity and not a resolution of the full problem. The new results answer its Problem 9.2 on the order of the inverse threshold (including the exact threshold for all primes and their prime-power predecessors); its proposed exact value is false. They also complete the example \(c=2/3\) singled out in its Problem 9.1 and determine the entire spectrum for infinitely many \(c\) in Problem 9.3.

## 1. What is already known and which problem is meant

The [Sun problem](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0201-0300.md#jsp-000299--how-large-can-a-subset-of-a-finite-integer-range-be-if-none-of-its-subset-sums-equals-a-prescribed-target) is the prescribed-target subset-sum extremum, not Erdős **#299** (a different question on unit fractions). The precise 1980 Erdős–Graham question (p. 59, as quoted in the primary paper and [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/361.lean)) fixes \(c>0\), lets \(n\) grow, and asks
\[
 f_c(n)=\max\{|A|: A\subseteq[1,\lfloor cn\rfloor]\cap\mathbb Z,\quad n\notin\Sigma(A)\},
\tag{1}
\]
and whether this varies irregularly with \(n\). Here \(\Sigma(A)\) means sums of distinct selected elements. All targets below are positive, so allowing the empty subset makes no difference.

[Matijasevick, arXiv:2611.17205v1](https://arxiv.org/html/2611.17205v1), Theorems 1.1 and 1.4 and Corollary 1.5, already gives the exact formula for \(c\ge1\), irregularity for \(0<c<1\), and the limit along least-non-divisor classes in a dyadic range. His Section 8 lists an existing Lean formalization of these conclusions for \(q=2,3\) and of irregularity. Write \(\operatorname{snd}(n)\) for the least positive integer not dividing \(n\); it is a prime power. Define \(\theta_q\) as in Proposition 3.1: the infimum of the range constants \(\theta\) for which, for **every fixed** \(s\) with \(\operatorname{snd}(s)=q\) and **every fixed** \(\varepsilon>0\), all sufficiently large integers \(T\) and all positive integers \(E\) with \(\theta E\le sT\) have the following property:
\[
 |A|\ge E/q+\varepsilon T,\quad A\subseteq[1,E]\quad\Longrightarrow\quad sT\in\Sigma(A).
\tag{2}
\]
For \(q\ge3\) our bound on the number of summands is no larger than the paper's, so our upper bounds also hold under that stronger interpretation of the definition. The lower bounds forbid any representation, hence apply under either interpretation. Its exact values \(\theta_2=1,\ \theta_3=2\) were already proved in Proposition 3.1 and are not new.

Bounded December 8 public-source screen: [award PR #2206](https://github.com/TheJustinSunPrize/awards/pull/2206) expressly leaves intermediate targets above the range open; #1578 is the narrower top-of-range case. The [#5158](https://github.com/TheJustinSunPrize/awards/pull/5158)/#4284 pinned file is actually the unit-fraction Erdős #299; its theorem starts with a bounded-gap infinite sequence and tests reciprocal subsums. #4866 supplies one finite example and #3545 is a registration using finite decisions. The scoped older PRs and primary-source queries revealed no same-range result for the new endpoints below. This is not exhaustive priority evidence. Nothing here uses the LeVeAT announcement.

## 2. Linear inverse threshold including the boundary

**Theorem 1.** Fix \(q\ge4\), \(s\ge1\) with \(\operatorname{snd}(s)=q\), and \(\varepsilon>0\). Then (2) holds whenever \(T\ge T_0(s,\varepsilon)\) and
\[
 (q-1)E\le sT.
\tag{3}
\]
At most \(q+\lceil 2s/\varepsilon\rceil\) terms are needed. In particular \(\theta_q\le q-1\).

**Dense additive-basis input.** In [Lev, *Optimal representations by sumsets and subset sums*](https://doi.org/10.1006/jnth.1997.2012) (JNT 62 (1997), 127–143), Theorem 1 and Lemma 1(ii), let \(B\subseteq[0,L]\) contain \(0,L\), let \(\gcd(B)=1\), and let \(m=|B|\ge3\). Take
\[
 k=\left\lfloor\frac{L-1}{m-2}\right\rfloor,\qquad
 \rho=(k+1)(m-2)+2-L\ge1.
\tag{4}
\]
His Lemma 1(ii) says that \((2k+1)B\), sums with repetitions allowed, contains the entire integer interval
\[
 [kL-k\rho,\,(k+1)L+k\rho].
\tag{5}
\]
In particular if \(y\ge kL\), subtract \(wL\) for \(w=\lfloor y/L\rfloor-k\ge0\). The residue \(y-wL\in[kL,(k+1)L)\) is in (5). Restore \(w\) copies of \(L\), using at most \(k+\lfloor y/L\rfloor+1\) summands. The exact hypotheses and endpoints were read in the [author's original DVI](https://math.haifa.ac.il/seva/Papers/lint.dvi) (pp. 1–2 of the manuscript), SHA-256 ca9d36f7ed42ad8abbf6cd822eee4345d767f9077690a504617b64d4bbc7578d. Its proof uses the same author's earlier [multiple-addition theorem](https://math.haifa.ac.il/seva/Papers/multiad.dvi). Prefer (5) over the different, uncentered interval theorem of Lev §2, Theorem 3.

**Good core and no repeated summands.** Put \(H=q+\lceil 2s/\varepsilon\rceil\). Call \(g\in A\) good if at least \(H\) unordered distinct pairs \(\{u,v\}\subseteq A\) have \(u+v=2g\). If \(C\) is the set of bad elements, there are fewer than \(H|C|\) nontrivial three-term progressions contained in \(C\), counting by middle term. Sample each element of \(C\) independently with probability \(1/(2\sqrt H)\), then delete one point per surviving three-term progression. The expected size of a resulting progression-free subset is at least \(3|C|/(8\sqrt H)\). Thus \(|C|=O_H(r_3(E))=o(E)\) by Roth's theorem. This is also Matijasevick's Lemma 2.2(b) up to the constant. Since \(E\ge\varepsilon T\) for any \(A\) satisfying (2), and \(E\le sT/(q-1)\) by (3), after increasing \(T_0\) we have \(|C|\le\varepsilon T/2\), uniformly over the allowed \(E\). In any expression using at most \(H\) terms of the good core, repeatedly replace two copies of a repeated \(g\) by a fresh such pair. Pairs with the same middle \(g\) are vertex-disjoint, so after removing two copies at most \(H-2\) pairs meet the remaining support. Add a pair avoiding that support. Excess multiplicity goes down, and any element still repeated was repeated already and is still good. This gives distinct summands of the original \(A\).

**Normalization.** Let \(G=A\setminus C\), \(d=\gcd(G)\), \(M=\max G\), \(L=M/d\), \(B=\{0\}\cup(G/d)\), \(y=sT/d\). Since \(|G|\ge E/q+\varepsilon T/2>E/q\) but \(|G|\le E/d\), we have \(d<q\), hence \(d\mid s\) and \(y\) is an integer. As \(L\le E\) and \(m=|G|+1\), for large \(T\) one has \(m\ge3\) and \(m-2=|G|-1>(L-1)/q\); (4) gives \(k\le q-1\). The scale limits use the actual maximum \(M\):
\[
 (q-1)L\le y,\qquad y/L=sT/M\le sT/|G|\le 2s/\varepsilon .
\]
The first inequality is nonstrict by (3); equality is permitted by the interval (5). Thus \(y\) has a representation by at most \((q-1)+\lceil2s/\varepsilon\rceil+1=H\) members of \(B\). Drop zeros, multiply by \(d\), and distinctify as just shown. This proves Theorem 1, with effective \(T_0\) if one fixes a quantitative Roth bound.

## 3. Sharp counterconstruction for prime and successor-prime parameters

**Theorem 2.** For any prime power \(q\ge4\), let \(p\) be the least prime with \(p\ge q\) (so \(p<2q\)) and \(h=p-q\). Then
\[
 \max\left\{q-2+\frac1q,\ q-1-\frac{h(h-1)}{q}\right\}
 \ \le\ \theta_q\ \le\ q-1.
\tag{6}
\]
In particular \(\theta_q=q-1\) if \(q\) or \(q+1\) is prime, including \(q=4\) and \(q=16\). Thus the exact-value proposal \(q-2+1/q\) in Problem 9.2 fails already at \(q=4\) (the answer is 3, not \(9/4\)) and at every prime \(q\ge5\).

The first lower bound in (6) is Matijasevick Proposition 3.1(d). For the new lower bound fix any
\[
 0\le \theta < B_p:=(p-1)(2-p/q).
\]
Choose a fixed real \(\lambda\in(\theta,B_p)\) and choose a fixed \(\alpha\) with
\[
 p/q-1<\alpha<1-\frac{\lambda}{p-1}.
\]
Such \(\alpha\in(0,1)\) exists by the choice of \(\lambda\). Set \(s=\operatorname{lcm}(1,\ldots,q-1)\), so \(\operatorname{snd}(s)=q\) and \(p\nmid s\). Let \(T\) tend to infinity with \(p\nmid T\), put \(t=sT\), \(E=\lceil t/\lambda\rceil\), and write \(r\equiv-t\bmod p\) with \(1\le r<p\). If desired keep \(\operatorname{snd}(t)=q\) by also excluding multiples of the prime underlying the prime power \(q\). For large such \(T\), \(\theta E\le t\le\lambda E <(p-1)(1-\alpha)E\). Consider
\[
 A=\{1\le a\le E:p\mid a\}\ \cup\
 \{(1-\alpha)E<a\le E:a\equiv r\bmod p\}.
\tag{7}
\]
The two parts are disjoint. If a subset had sum \(t\), its number \(j\) of second-part elements would satisfy \(-jt\equiv t\bmod p\). Since \(p\nmid t\), it would use at least \(p-1\) of those large elements, whose sum already exceeds \(t\). Thus \(A\) avoids \(t\). Moreover
\[
 |A|\ge(1+\alpha)E/p-2=E/q+\delta E-2,\qquad
 \delta=(1+\alpha)/p-1/q>0.
\]
Since \(E\ge sT/\lambda\), this violates (2) for the **fixed** \(\varepsilon=\delta s/(2\lambda)>0\) and all sufficiently large \(T\) in the subsequence. Hence \(\theta_q\ge B_p\). Expanding \(B_p=(q+h-1)(1-h/q)=q-1-h(h-1)/q\) gives (6). No sharpness claim is made when this lower bound and the upper bound differ.

## 4. Enlarged least-non-divisor ranges and complete spectra

For \(0<c<1\) define the prior piecewise candidate
\[
 \varphi_q(c)=
 \begin{cases}c/q,&c\le 1/2,\\
 c-\frac12+(1-c)/q,&c>1/2.
 \end{cases}
\]
For every fixed prime power \(q\) such that
\[
 (q-1)\min(c,1-c)\le1,
\tag{8}
\]
we now have \(f_c(n)/n\le\varphi_q(c)+o(1)\) uniformly along \(\operatorname{snd}(n)\ge q\), and along \(\operatorname{snd}(n)=q\) convergence to \(\varphi_q(c)\). For \(q=2,3\) use Matijasevick; for \(q\ge4\) put \(s=\operatorname{lcm}(1,\ldots,q-1)\mid n\), \(T=n/s\). If \(c\le1/2\), use Theorem 1 at \(E=\lfloor cn\rfloor\). If \(c>1/2\), set \(M=\lfloor cn\rfloor\), \(D=n-M\); apply it to \([1,D-1]\), whose endpoint is at most \((1-c)n\), and in \([D,M]\) pair \(x\leftrightarrow n-x\). This gives at most \(M-n/2+1\) elements there. The desired \(o(n)\) upper bound follows by choosing an arbitrary fixed error \(\eta n\), equivalent to \(\varepsilon T\) with \(\varepsilon=\eta s\), then taking \(n\) large. The matching lower bound on \(\operatorname{snd}(n)=q\) is the multiples of \(q\), plus (when \(c>1/2\)) the integers \(x>n/2\) in residues neither \(0\) nor \(n\) mod \(q\). Two such extra elements exceed \(n\); a single extra element cannot have the correct residue. The size is \(\varphi_q(c)n+O_q(1)\).

**Corollary A.** For each prime power \(Q\ge3\), set \(c=1/(Q-1)\). The full limit set is
\[
 \left\{\frac1{(Q-1)r}: 2\le r\le Q,\ r\text{ a prime power}\right\}.
\tag{9}
\]
Indeed, for the finitely many classes \(\operatorname{snd}(n)=r<Q\) use (8) and its sharp lower bound. Each such class is infinite. The remaining range \(\operatorname{snd}(n)\ge Q\), treated with the fixed parameter \(Q\), has upper bound \(c/Q+o(1)\). For every \(n\), the integers in \((n/Q,n/(Q-1)]\) avoid \(n\): fewer than \(Q-1\) terms sum below \(n\); \(Q-1\ge2\) distinct terms cannot all equal \(n/(Q-1)\); \(Q\) or more terms exceed \(n\). The count is \(cn/Q+O(1)\). This matches the full remaining range, not just a subsequence with a growing least non-divisor. At \(c=1/3\) the spectrum is \(\{1/12,1/9,1/6\}\). The instance \(Q=3,\ c=1/2\) is the prior Corollary 1.6.

**Corollary B.** At \(c=2/3\) the full limit set is \(\{1/4,5/18,1/3\}\). The classes \(\operatorname{snd}(n)=2,3\) give the last two values by the earlier results. On the whole remaining range \(\operatorname{snd}(n)\ge4\), (8) with \(q=4\) gives upper limit \(1/4\) at equality of the range condition. To obtain the matching lower bound for *all* \(n\), put \(M=\lfloor2n/3\rfloor\), \(D=n-M=\lceil n/3\rceil\), and use \((n/4,D)\cup(n/2,M]\), intersected with the integers. A subset using no term of the upper interval has at most three lower terms summing below \(n\), or at least four summing above \(n\). With one upper term the required remainder is in \([D,n/2)\), impossible both for one lower term and for at least two; two upper terms are already too large. This gives size \(n/4+O(1)\).

## 5. Remaining gaps

This proves the \(O(q)\) question and exact \(\theta_q\) in the stated families, with the general extra lower bound (6). For composite prime powers with \(p-q\ge2\), the exact inverse threshold may still differ from \(q-1\). The broader exact extremal asymptotics and full limit spectrum for arbitrary \(0<c<1\) remain open here, especially least-non-divisor classes outside (8). Sections 2–4 are a mathematical transfer and original counterconstruction, not an award submission or a new kernel-checked proof.
