# JSP-000299: stratified Apéry exclusion and a common-period obstruction

This joins the Apéry size estimate with the maximal-period cyclic quotient. It is important to distinguish the small nondivisor of the semigroup multiplicity from the stabilizer index of a completely different sumset.

Let $S$ have Frobenius number $n\equiv6\bmod12$, multiplicity $a$, and let $E=\lfloor2n/5\rfloor$. As before, $w_x$ is its minimum in each class $x\bmod a$ and $v(t)$ is the density of $R(t)=\{x:w_x\le tn\}$.

## 1. Stratified five-level coupling

Set $h=2/25$. Take five random offsets $Z_0,\ldots,Z_4$, each uniform marginally in $[0,h]$, with fixed sum $5h/2$. For two offsets use an opposite pair. For the other three, use $(V,h/2+V,h-2V)$ with $V$ uniform on $[0,h/2]$ and uniformly permute their labels: the first two intensity measures combine to $2/h$ on the full interval, and the third has intensity $1/h$, so each permuted marginal is uniform. Their sum is $3h/2$.

Then $T_i=ih+Z_i$ has uniform total intensity $1/h$ on $[0,2/5]$, constant total $\sum_iT_i=1$, and deterministic lower floors $T_i\ge ih$. For each tuple the sumset $X=R(T_0)+\cdots+R(T_4)$ omits $r=n\bmod a$ by padding with the period $a$. If its stabilizer $H$ has index $d$, its quotient sum also omits $n\bmod d$.

**Exclusion lemma.** If $b\in S$ satisfies $0<b\le hn$ and $jb\equiv n\bmod d$ for some $0\le j\le10$, then $d$ cannot be the stabilizer index of any of these tuples. Indeed the $i$-th quotient layer contains every $kb\bmod d$ for $0\le k\le i$, and the sum of the integer intervals $[0,i]$, $i=0,\ldots,4$, is $[0,10]$. This argument does not suppose $d$ is prime. The witness $b$ may vary with $d$.

The contribution of $d=4$ alone can be excluded with the longer threshold $b\le 6n/25=0.24n$, provided $4\nmid b$. The two highest coordinates $T_3,T_4$ both exceed that threshold. An even nonmultiple of 4 is the target class itself, and an odd class doubles to the target class.

Consequently the following are sufficient witnesses, required only when the corresponding $d$ divides $a$ but not $n$:

| $d$ to exclude | sufficient witness $b\in S$ |
| --- | --- |
| 4 | $b\le 6n/25$, $4\nmid b$ |
| 5, 7, 11 | $b\le 2n/25$, $d\nmid b$ |
| 8 | $b\le 2n/25$, $4\nmid b$ |
| 9 | $b\le 2n/25$, $9\nmid b$ |

For $8$, every such $b$ generates a group containing the target of exact 2-adic valuation one; for $9$ the target, when nonzero, is a multiple of 3. In each case a suitable coefficient is at most the order minus one, hence at most 10.

If $D$ is any lower bound on the remaining stabilizer indices in this coupling, the Kneser estimate and exact integer rounding of the cited Apéry note immediately give
$$
 |S\cap[1,E]|\le \frac{2n}{25}\left(1+\frac3D\right)+\frac{3a}{8}+1.
\tag{1}
$$
Indeed, pointwise $\sum_i v(T_i)\le1+3/D$, and the marginals still integrate the entire interval exactly once with intensity $25/2$.

Examples:
* To get $0.11n+3a/8+1$, it suffices to eliminate $4,5,7$ (all other positive $d<8$ divide $n$).
* Along $35\mid n$, just one nonmultiple of 4 in $S$ by $0.24n$ suffices for that upper bound.
* Along $3465=5\cdot7\cdot9\cdot11\mid n$, the only eligible indices below 12 are 4 and 8. One nonmultiple of 4 in $S$ by $0.08n$ then gives $0.10n+3a/8+1$, sharp asymptotically for $a=o(n)$ as an upper bound, with baseline $4\mathbb N\cap[1,E]$. Without this short witness the implication does not follow.

These are statements about semigroups with the explicitly stated short witnesses, not blanket estimates for every original avoiding set.

## 2. A short period fills a forbidden residue orbit in the maximal-period quotient

Choose any cutoff $M\in S$ with $2M<n<3M$. Let $B=S\cap[0,M]$, $A=B\bmod M$, $H=\operatorname{Stab}(3A)$, $d=M/|H|$, and $P=A\bmod d$. If $ja\le n-2M$, then
$$
 n-ja\bmod d\notin3P.
\tag{2}
$$
In fact $n-ja\notin S$. If its residue modulo $M$ were in $3A$, realize it by three members of $B$, of total at most $3M$. Since $2M\le n-ja<3M$, any such nonnegative representative is at most $n-ja$ (at equality $n-ja=2M$, a representative $3M$ has the same residue, but that event is itself impossible: $ja+2M=n$ would give $n\in S$). Padding by $M$ contradicts the gap. Projection to $\mathbb Z/d$ preserves this omission because $3A$ is $H$-periodic. This shows exactly which indices and periods can be combined; it does not equate $d$ with a divisor of $a$.

Put $e=\gcd(a,d)$. If
$$
 (d/e-1)a\le n-2M,
\tag{3}
$$
the forbidden values in (2) traverse the full class $n\bmod e$ in $\mathbb Z/d$. Hence $n\bmod e$ is absent from $3(B\bmod e)$. In particular $e\nmid n$. One can always choose $M=a\lfloor E/a\rfloor$ at cost $O(a)$ in the original cap. In that choice $a\mid M$; condition (3) holds automatically if the nontrivial stabilizer $H$ intersects the subgroup $\langle a\bmod M\rangle$ nontrivially. The order of $a$ falls by at least a factor of two on taking the quotient, and $n-2M\ge M/2$.

If $|B|>(0.11+\delta)n$ and (3) holds, then $e$ is **not** any of $4,5,7,8,9,11$. To see this, the projection $Q=B\bmod e$ has density greater than $0.275$ since $M\le0.4n$: each class has at most $M/e+O(1)$ points, so the assertion is for these bounded indices. It contains zero and has $n\bmod e\notin3Q$.
* $e=4$: every nonzero class either is the target or doubles to it.
* $e=5,7$: Cauchy–Davenport gives $|Q|\le2$. It is non-singleton; its two distinct classes have three disjoint pair layers. The fixed two-track refill excludes them (the original gcd-one reduction still applies to $B$; for $e=5,7$ a nonzero class is a unit anyway).
* $e=8$: normalize the target to 2 by a unit. Classes 2, 6, 1 and 5 are forbidden respectively by using one, three, two and two copies. The residual possible nonzero classes 3, 4, 7 are pairwise incompatible (3+7 hits 2, and adding 4 to two copies of either 3 or 7 hits 2). Thus $|Q|\le2$.
* $e=9$: normalize the target to 3. Neither nonzero multiple of 3, nor a unit $x\equiv1\bmod3$, can lie in $Q$. Two different residues from $\{2,5,8\}$ would give all three multiples of 3 among their triple sums. Again $|Q|\le2$.
* $e=11$: $|Q|\ge4$ and necessarily $|3Q|\le10$. Cauchy–Davenport forces $|Q|=4$, $|3Q|=10$, $|2Q|=7$. Vosper makes $Q$ a four-term progression. The seven pair layers then give $|2B|\ge(7/2)|B|-7$ by the same [parallel-fiber theorem](https://arxiv.org/abs/0710.3127), incompatible with the $0.37n+o(n)$ two-sum bound for any such counterexample.

Thus for example along $3465\mid n$, a candidate of sublinear multiplicity $a=o(n)$ that exceeds $0.11n$ with a fixed margin may be cut at such an $M$ without losing that margin. If its cyclic stabilizer reduces the order of $a$ and $\gcd(a,d)\le11$, it is impossible: the only nondivisors at most 11 on that subsequence are 4 and 8. This is a joint obstruction, leaving the cases of trivial intersection with the period subgroup or larger common divisor untouched.

The general middle remains open, including linear multiplicity and candidates whose initial part up to $0.08n$ remains in $4\mathbb N$ on the divisible subsequence. Neither (1) nor (2) declares a universal limit.
