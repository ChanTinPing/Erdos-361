# JSP-000299, q=4 and c=2/5: cyclic quotient of a high-doubling core

This is a supplement to two-track exclusion and Freiman dimension. It supplies a genuine transfer from prime cyclic inverse theorems to the integer core. It does **not** settle all scales, nor does it exclude every Freiman-dimension-one core with smaller doubling.

## 1. Exact bridge and quantitative range

Use the same good core $B$, $0,M\in B$, $M=\max B\le2n/5$, $\gcd B=1$, $K=|B|/n>0.11+\delta$, and $n\notin hB$ for $h\le100$. Restrict this note to the high-doubling branch
$$
 |2B|\ge(10/3)|B|-o(n).
\tag{1}
$$
Projection to $\mathbb Z/M$ gives $A$, with $|A|=|B|-1$. Write $r=n\bmod M$. The preceding Lev bound gives $M/n\ge29/75-o(1)$, hence $2M<n<3M$. If $r$ were in $3A$, a corresponding sum of three integer members of $B$ would be one of $r,r+M,r+2M=n$ (the next possible representative exceeds $3M$); padding by at most two copies of $M$ would hit $n$. In particular
$$
 r\notin3A.
\tag{2}
$$
There is also a fine growth bound
$$
 |3B|-|2B|\ge |3A|.
\tag{3}
$$
Indeed for a residue already in $2A$, the corresponding finite set of integer representatives in $2B$ gains at least one new point after adjoining its translate by $M$, since $0,M\in B$; a new residue in $3A\setminus2A$ contributes at least one.

Let $H=\operatorname{Stab}(3A)$, $d=M/|H|$, and $P$ be the image of $A$ in $\mathbb Z/d$. By (2), $d\nmid n$ (as $H\subset3A$), and $3P$ is aperiodic. The set $P$ contains zero, generates its quotient, and is non-singleton. So $2P$ is aperiodic as well. Kneser gives
$$
 |3P|\ge|2P|+|P|-1\ge3|P|-2.
\tag{4}
$$
Here are the numerical consequences, omitting lower-order terms only where indicated:
$$
 |P|>\frac{11d}{40},\qquad |3P|<\frac{5d}{6},\qquad
 e:=|2P|-2|P|\le \frac{d}{116}+1+o(d).
\tag{5}
$$
For the first, $|P||H|\ge|A|>(0.11+\delta)n-O(1)$ and $M\le0.4n$. For the second, the disjoint $3B,n-3B$ have union in $[n-3M,3M]$, hence $|3B|\le3M-n/2+O(1)$; by (1) and (3),
$$
 \frac{|3P|}{d}=\frac{|3A|}{M}
 \le 3-\frac{n/2+(10/3)|B|}{M}+o(1)<5/6.
$$
For the last, $|3A|-3|A|\le (0.7-(19/3)K)n+o(n)\le n/300+o(n)$, and (4) gives $e\le(|3A|-3|A|)/|H|+1$. Then $M/n\ge29/75-o(1)$ yields the coefficient $1/116$. In any fixed-excess sequence the third inequality can also be taken without its $o(d)$ for all sufficiently large $n$, since $K>0.11+\delta$ supplies a strictly improved coefficient before dividing by $|H|$.

A general **rectification-to-lift** rule: if $P$ is in a cyclic arithmetic progression of length $L$ and nonzero difference of order strictly greater than $2(L-1)$, define $j(b)$ by the integer coordinate of $b\bmod d$ in that progression. Then $b\mapsto(b,j(b))$ preserves all two-sum equalities: the differences of the two candidate index sums are annihilated by the progression difference and have absolute value at most $2(L-1)$. The converse follows from the first coordinate itself. Since $0,M$ have equal second coordinate and $P$ has at least two elements, the image is noncollinear. This rules out Freiman dimension one. The same argument applies to the unsaturated cyclic set $A$ as well as any quotient $P$.

## 2. Prime index: complete rectification under (1)

Assume $d=p$ prime. For $p\ge79$, use [Candela–González-Sánchez–Grynkiewicz, Theorem 2.1](https://arxiv.org/pdf/1909.07967#page=5) with $\epsilon=3/5$. The positive cubic root in that theorem exceeds $0.23$ (the polynomial is negative at $0.23$). From (5),
$$
 e+3\le p/116+4<0.23(11p/40)<0.23|P|;
 \qquad |2P|\le(5/6-11/40)p+1<0.6p.
$$
Thus $P$ lies in a progression of length at most $|P|+e+1$, below $p/2$: use $|P|\le(5p/6+2)/3$ from (4). Its difference has order $p$, so it rectifies.

For $5\le p\le73$, put $k_{\min}=\lfloor 11p/40\rfloor+1$ and $s_{\max}=\lceil5p/6\rceil-1$. The exact bound $e\le s_{\max}-3k_{\min}+1$ is at most 1. A finite arithmetic list suffices; it does not enumerate any subsets:
$$
\begin{array}{c|rrrrrrrrrr}
p&5&7&11&13&17&19&23&29&31&37\\
e_{\max}&-1&0&-2&-1&0&-2&-1&1&-1&-2\\
p&41&43&47&53&59&61&67&71&73\\
e_{\max}&-1&0&1&0&-1&0&-1&0&-2
\end{array}
$$
Indices 2 and 3 already divide $n$. The $e_{\max}<-1$ cases contradict (4). For $p=5,7$, (4) bounds $|P|\le2$, making it a two-point progression. For $e=-1$ use Vosper on $P+P$. For $e=0$ (outside $p=5,7$), the hypotheses of [Hamidoune–Rødseth, Theorem 3](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9235.pdf#page=2) hold: $|P|\ge4$, $7\le|2P|=2|P|\le p-4$. It gives a progression of length $|P|+1<p/2$. If $e=1$, the table and Cauchy–Davenport force $|3P|=3|P|=|2P|+|P|-1$, so Vosper on $(2P)+P$ already makes $P$ a progression (indeed a contradiction to $e=1$). Again all these short progressions rectify. Thus **every prime stabilizer index is incompatible with Freiman dimension one in the high-doubling branch**, including prime $M$ and nontrivial $H$ of prime index.

## 3. Small composite indices also excluded (any dimension)

Here is a separate observation about the indices $d\le13$. In particular, it does not assume $\operatorname{dim}_{\!F} B=1$. If $P$ has two elements and $d\ge3$, then the three pair-residue layers are distinct; the fixed two-track proof applies directly. If $P$ is a three-term arithmetic progression, its difference is a unit since $P$ generates and contains zero. At $d\ge7$ the seven triple layers are disjoint, giving $|3B|\ge7|B|-14$ as in that note. If $P$ has three points and its six unordered pair sums have no collisions, then all six pair layers are disjoint, giving $|2B|\ge4|B|-6$. If instead a collision occurs, either one of the three points is the midpoint of the other two (an arithmetic progression), or two distinct points have difference of order 2 (their doubles coincide).

* $d=4$: a nonzero $x\in P$ either equals the target class 2 or is odd, in which case $x+x$ equals that class. This contradicts (2).
* $d=6$: divides $n$.
* $d=8$: (5) forces $|P|\ge3$, but (4) gives $|3P|\ge7>5d/6$.
* $d=9$: (4) and (5) force three points and $|2P|=5$. The collision forces a three-term progression, since there is no order-2 difference.
* $d=10$: again three points. Six pair layers are impossible, a three-term progression is impossible, and an order-2 difference gives at most two different residues modulo 5; the latter are both occupied since $P$ generates. Their three pair layers modulo 5 are distinct, so the two-track proof applies.
* $d=12$: four or more points give $|3P|\ge10$, contradicting the strict $|3P|<10$.

For the primes $5,7$ the two-track route applies; $11$ is infeasible by (4). For $13$ the prime argument gives a four-point arithmetic progression. The distinct pair layers of four parallel rows yield $|2B|\ge(7/2)|B|-7$ by [Grynkiewicz–Serra, Theorem 1.2(i)](https://arxiv.org/abs/0710.3127), contradicting $|2B|\le0.37n+o(n)$. Thus any high-doubling remainder has $d\ge14$, and if its Freiman dimension is one, $d$ is composite.

## 4. What is still missing

The composite quotient with $d\ge14$ has both the target omission (2) and a small normalized doubling excess (5), and must be non-rectifiable in a short progression to keep dimension one. The known [Lev theorem for doubling below $9/4$ in arbitrary cyclic groups](https://arxiv.org/abs/2010.03410) has a density alternative; at $|P|/d>0.275$ its conclusion does not supply the needed rectification. It cannot simply replace the prime theorem. Also the argument assumes (1); the entire dimension-one interval between the established near-$3|B|$ inverse stability and $(10/3)|B|$ remains independent. No general coefficient $0.11$ is claimed.
