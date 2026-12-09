# JSP-000299 / Erdős #361 — uniform semigroup reduction and complementary spectra

This is a reduction of the remaining full problem, not a claimed formula for every \(c\). The prior endpoint reciprocal and complementary spectra transferred exact bands only at \(c=1/m\) and \(1-1/m\). The new conclusion transfers the entire spectrum for every complementary pair, with no restriction on \(n\) or its least nondivisor.

## 1. Distinct subset sums versus numerical semigroups

For integer \(0\le M<n\), let \(F(n,M)\) be the award problem's maximum cardinality of an \(A\subseteq[1,M]\) avoiding \(n\) as a sum of distinct elements, and let
\[
G(n,M)=\max_{S}\lvert S\cap[1,M]\rvert ,
\]
where \(S\subseteq\mathbb Z_{\ge0}\) is a numerical semigroup (contains zero, is closed under addition, and has finite complement) with Frobenius number exactly \(n\). Write \(R(n)=r_3(n)\) for the largest 3-term-progression-free subset size of \([1,n]\), with the three terms required distinct. Uniformly for every \(M<n\),
\[
0\ \le\ F(n,M)-G(n,M)\
\le C n^{1/3}R(n)^{2/3}=o(n). \tag{1}
\]
The last statement is Roth's theorem. Any lower bound for \(G\) follows directly for \(F\); (1) also transfers asymptotic upper bounds on \(G\) to \(F\).

**Proof.** A permissible semigroup gives an avoiding subset, so \(G\le F\). Conversely take a maximum avoiding \(A\). Fix \(0<\delta\le1\), set \(H=\lceil1/\delta\rceil+1\), and let \(B\) be the elements of \(A\) that are the midpoint of fewer than \(H\) pairs of unequal members of \(A\). The number of 3-term progressions in \(B\) is at most \(H|B|\), by assigning a progression to its midpoint. Retain each member of \(B\) with probability \(p=(2H)^{-1/2}\); removing one point per retained progression leaves an expected progression-free subset of size at least \(p|B|-p^3H|B|=p|B|/2\). Thus \(|B|\le2\sqrt{2H}R(n)\).

Let \(A'=A\setminus(B\cup[1,\lfloor\delta n\rfloor])\). In a sum of members of \(A'\) equalling \(n\), even with repetitions, the number \(h\) of terms is at most \(1/\delta<H\). If some value \(g\) is repeated, replace two copies by a pair of distinct elements of \(A\) with midpoint \(g\), avoiding all values presently in the sum. The midpoint pairs for fixed \(g\) are disjoint, so fewer than \(H\) pairs are forbidden. A replacement reduces the excess multiplicity and introduces no fresh repeated value; every value that must still be replaced belongs to \(A'\). Iteration would produce a distinct subset of \(A\) summing to \(n\), which is impossible. Therefore \(n\notin\langle A'\rangle\). Adjoining all integers greater than \(n\) preserves closure and cannot add \(n\); this gives a numerical semigroup with Frobenius number \(n\) and with at least \(|A'|\) points up to \(M\). We lose at most \(\delta n+2\sqrt{2H}R(n)\) terms. Taking \(\delta=(R(n)/n)^{2/3}\) proves (1), with an absolute constant. This uses the bounded-length midpoint distinctification device of [Matijasevick §2.1](https://arxiv.org/html/2611.17205v1#S2.SS1) after truncation, rather than treating the whole original set as a semigroup. \(\square\)

## 2. Reflection at the Frobenius target

Let \(\lceil n/2\rceil\le M<n\), set \(D=n-M-1\) and \(P=M-\lfloor n/2\rfloor\). Then
\[
G(n,M)=P+G(n,D), \tag{2}
\]
exactly for both parities. Among members of \([1,M]\), the unpaired low part is \([1,D]\); each of the \(P\) disjoint pairs is \(\{y,n-y\}\) for \(n-M\le y\le\lfloor(n-1)/2\rfloor\). The midpoint \(n/2\), when integral, never belongs to a semigroup omitting \(n\). Thus pairing gives the upper bound.

For the reverse bound, take \(S\) attaining \(G(n,D)\). Retain its points in \([1,D]\); for every pair choose the lower \(y\) if \(y\in S\), and the upper \(n-y\) otherwise. A sum of the chosen points, allowing repetition, cannot equal \(n\). If it uses no high member all terms belong to \(S\); if it uses one high member \(n-y\), its other terms would represent \(y\notin S\); if it uses at least two high members their sum exceeds \(n\). The generated semigroup together with all integers above \(n\) has Frobenius number \(n\) and at least \(P+G(n,D)\) points up to \(M\). This proves (2). The same construction extending an arbitrary such \(S\) using all lower/upper pairs (take \(M=n-1\)) shows we can maximize over symmetric semigroups for odd \(n\), and pseudo-symmetric ones for even \(n\): each noncentral complementary pair has exactly one member and the center is omitted.

For the original distinct-sum problem, pairing also gives a direct upper bound: the pair midpoint may add one point only for even \(n\). Thus
\[
-Cn^{1/3}R(n)^{2/3}
\;\le\; F(n,M)-P-F(n,D) \;\le\;{\bf1}_{2\mid n}. \tag{3}
\]
For the lower bound use \(F(n,M)\ge G(n,M)=P+G(n,D)\), then (1).

## 3. Consequences and limitation

Write \(f_c(n)=F(n,\lfloor cn\rfloor)\) for \(0<c<1\). Since \(n-\lfloor cn\rfloor-1\) and \(\lfloor(1-c)n\rfloor\) differ by at most one and \(F\) changes by at most one upon a unit change in its cap, (3) gives
\[
\frac{f_c(n)}{n}-\frac{f_{1-c}(n)}{n}=c-\tfrac12+o(1)
\qquad(0<c<1), \tag{4}
\]
with error uniform in \(c\). At the middle rounding exception \(M<\lceil n/2\rceil\) when \(c\ge1/2\), \(n\) is odd and both caps equal \(\lfloor n/2\rfloor\), so the error is less than \(1/n\). In particular the set of subsequential limits for the cap \(c\), on **any** common index subsequence, is the set for cap \(1-c\) translated by \(c-\tfrac12\). This transfers exact spectrum, limsup, liminf and convergence for every prescribed subsequence, not just those for which the least nondivisor is fixed. Together with the prior \(c\ge1\) answer, it reduces all unresolved first-order caps to \(0<c<1/2\). It does not imply equality of the unnormalized integer extremal counts, or a formula for the remaining lower-half spectrum.

A next formulation is to optimize the initial counting function of a symmetric/pseudo-symmetric numerical semigroup of Frobenius number \(n\), rather than to optimize over arbitrary avoiding sets. For example, fixed multiplicity/\(n\) leaves bounded integer heights in its Apéry description, but the number of residues can grow with \(n\); counting results such as [Li, *Counting numerical semigroups by Frobenius number, multiplicity, and depth*](https://escholarship.org/uc/item/38w3q7f8) do not automatically bound this extremal initial counting function. Direct continuous thickening of an avoiding set can hit \(n\) through rounding/carries or erase modular obstructions, so it does not establish the remaining answer.
