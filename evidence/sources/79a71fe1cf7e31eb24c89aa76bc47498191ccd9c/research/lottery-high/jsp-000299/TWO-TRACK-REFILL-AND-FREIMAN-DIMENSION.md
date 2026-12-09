# JSP-000299, q=4 and c=2/5: exact two-track exclusion and the remaining Freiman dimensions

Set $n\equiv6\pmod {12}$, $E=\lfloor2n/5\rfloor$. The sharp general upper bound $11n/100+o(n)$ is **not proved here**. We obtain a structural reduction for any counterexample with a fixed linear excess over $11n/100$: the Roth-good core either has Freiman dimension 1, or its planar model has three tracks with a common arithmetic step at most 6, or has two tracks whose integer projection cannot be put in a common congruence modulus $d\ge2$. In particular, **every two-track planar model with a common congruence modulus $d\ge2$ is excluded**, without a near-full-progression assumption. The three-track branch needs neither Jin's near-$3k$ theorem nor a reduction to the $10k/3$ threshold.

## 1. Setup and the geometric reduction

Take a sequence of alleged counterexamples with uniform fixed excess. Use the good core of the exterior-band argument, with fixed distinctification budget 100, and put $B=\{0\}\cup G$, $K=|B|/n$, $M=\max B$. Thus $K>0.11+\delta$ eventually for some $\delta>0$, and $n\notin hB$ for $h\le100$. All subsequent normalized inequalities are limiting statements after passing to subsequences; $O(1)$ integer rounding errors disappear, and refill intervals are entered with a fixed positive margin. If $g=\gcd B>1$, then $g\le3$, $g\mid n$, and the Lev block applied to $B/g$ has $\kappa\le1$ because $M/(g|B|)<2$. This represents $n/g$ in a fixed number of terms. Thus $g=1$.

Since $3B\cap(n-3B)=\varnothing$ and $3B\subset[0,3M]$, we have $|3B|/n\le0.7+o(1)$ (in fact $3M/n-1/2+O(1/n)$ when $3M>n$). The [Lev increment bound](https://doi.org/10.1006/jnth.1996.0065) is $\min(M,3(|B|-2)+1)$, which is at least $0.33n-o(n)$: if $M\le 3|B|+O(1)$, the original Lev interval bound would represent $n$ since $\kappa\le2$ and the left endpoint is at most $2M<n$. Hence
$$
 |2B|/n\le0.7-3K+o(1)\le0.37+o(1).
\tag{1}
$$
Freiman's dimension lemma excludes dimension at least 3, whose doubling is at least $4|B|-6$. When the dimension is 2, take a rational Freiman-2 embedding with actual $b\in B$ as the first coordinate, and clear second-coordinate denominators. To see this is possible, use the vector space of rational functions on $B$ preserving all two-sum equalities: the constant map and $b\mapsto b$ span the one-dimensional affine models, and an independent rational map gives rank two. The embedding preserves two-sum equalities in both directions, since its first coordinate is $b$ itself.

By [Grynkiewicz–Serra, Theorem 1.1(i)](https://arxiv.org/abs/0710.3127) with $s=4$, a sufficiently large planar set which cannot be covered by three parallel lines has doubling at least $3.5|B|-7$. Thus the planar set lies on two or three parallel tracks. Each track contains integer points; pick the common primitive lattice direction $(d,u)$, $d>0$ (a populous track cannot be vertical as the first coordinate is injective). Consequently every per-track projection has a fixed residue modulo $d$. Noncollinearity excludes one track.

For three tracks, their heights along the integer linear functional $(x,y)\mapsto dy-ux$ must be an arithmetic progression. Otherwise the six pair-height sums are distinct, giving $|2B|\ge4|B|-6$. Label the heights $0,1,2$ by their progression indices. Bezout gives an integer point whose functional value is their common difference; the projected residues are therefore $r_0+jr\bmod d$. The track containing 0 and $\gcd B=1$ give $\gcd(d,r)=1$. When $d\ge7$, the seven triple-height sums have distinct residues modulo $d$, hence the per-height lower bounds can be added in the **integer** sumset without assuming a Freiman-3 embedding. Writing $w_i$ for the track cardinalities, for example use identities with triple indices
$$
 000,\ 001,\ 002,\ 111,\ 112,\ 122,\ 222 .
$$
Each track appears seven times altogether. The elementary sumset size bound $|A_1+A_2+A_3|\ge\sum_i|A_i|-2$ on each of these seven levels gives $|3B|\ge7|B|-14$, impossible. This rules out three tracks with $d\ge7$. Also, irrespective of $d$, the two-sum levels imply
$$
 |2B|\ge 3|B|+\max\{|B|-2w_1,w_1\}-5.
\tag{2}
$$
At the $K=0.11$ boundary this traps the middle weight in $[0.035,0.040]n+o(n)$. A small-modulus three-track collision in the triple sum is not ruled out by (2).

## 2. Refill notation and the two-track input

For two tracks write $B_0\ni0,B_1$ and $X=|B_0|/n,Y=|B_1|/n$, so $X+Y=K$. The three integer sets
$$
 2B_0,\quad B_0+B_1,\quad 2B_1
$$
are disjoint by preservation of the distinct two-sum heights. In particular from (1), for $i=0,1$,
$$
 \frac{|2B_i|-2|B_i|}{n}\le0.7-6K+o(1)<0.04.
\tag{3}
$$
When the projected common residue modulus is $d\ge2$, write the two residues as $0,r\bmod d$ with $\gcd(d,r)=1$. If $d\ge8$, the combined capacity $0.8/d\le0.1$ is already insufficient. All that follows remains valid if the projected tracks happen to share a congruence modulus other than the primitive direction's first coordinate.

We use the following normalized refill rule in an arithmetic lane. Suppose a lane of scaled endpoints $a,b$ and size $Tn+o(n)$ has actual difference gcd $g$, let $D=b-a$, $W=gT$. Then [Lev's interval theorem, in the stated form in Theorem 10(i)](https://arxiv.org/pdf/2110.03554#page=6) gives, for $h\ge2\kappa$, the full interval of the correct residue between
$$
 ha+C_\kappa \quad\text{and}\quad hb-C_\kappa,\qquad
 C_\kappa=\kappa(2D-(\kappa+1)W),
\tag{4}
$$
up to $O_g(1/n)$ rounding; $\kappa=\lfloor(Dn/g-1)/(|B_i|-2)\rfloor$ in integer coordinates. For uniform density greater than half of the containing interval, $g$ is the ambient lane step (otherwise the capacity is too small), $\kappa=1$, and $C_1=2(D-W)$ in the limit. In the nontrivial boundary cases use (4) with integer endpoints and the appropriate $\kappa$; all appeals below have slack on the target. If $|2B_i|-2|B_i|<0.04n+o(n)$ and $T>0.04$, [Freiman's $3k-4$ theorem](https://arxiv.org/pdf/2110.03554#page=5) gives the diameter bound $D\le g(T+0.04)$ in its actual difference gcd. Indeed the short covering progression's difference divides that gcd, and its length is at most $|2B_i|-|B_i|+1$. Thus this lane is strictly dense in its actual progression, with $C_1\le0.08g$. This argument works with either track.

For a dense lane with lower endpoint $a$, the $j$-fold block from (4) simplifies to
$$
 L_j=(j-2)a+2b-2W,\qquad U_j=2a+(j-2)b+2W.
\tag{5}
$$
In particular $L_j\le j(0.4-W)$ and $U_j\ge jW$ for $j\ge2$.

## 3. Common residue steps $3\le d\le7$

* **$d=7$.** Both $X,Y>0.11-0.4/7$. Thus $B_0$ is strictly dense, has hole-width $b_0-7X<0.03$, and $B_1$ has first point at $a_1<0.03$. Choose the least $\ell\in[0,6]$ with $\ell r\equiv n\bmod7$. Subtract $\ell$ copies of that first point, leaving a multiple of 7 above $0.82n$. The fourfold block of $B_0$ covers it, as its lower endpoint is below $0.06n$ and its upper endpoint above $n$.
* **$d=6$.** $X>0.11-0.4/6>1/30$. But $B_0/6$ avoids a representation of the odd target $n/6$ at cap $2/5$, so the known odd bound $c/2$ gives $X\le1/30+o(1)$.
* **$d=5$, $5\mid n$.** $B_0/5$ has $q=4$ and cap $2/5$. Even the old $7/60$ envelope gives $X\le7/300+o(1)$, contrary to $X>0.03$.
* **$d=5$, $5\nmid n$.** If $X>0.04$, $B_0$ is dense. Let $\ell\in[1,4]$ hit the residue. Subtract $\ell$ copies of the first outside point, which is at most $(0.4-5Y)n+o(n)$. The multiple of 5 left exceeds the dense left intercept $2(b_0-5X)n+o(n)$: the difference is at least $0.2-0.4\ell+5\ell Y+10X$, positive by $X+Y>0.11$ and $X\le0.08$ (for $\ell=1,2$ positivity follows directly from $X>0.04$ or $X+Y>0.11$). A sufficiently long fixed block of $B_0$ reaches above $n$. If $X\le0.04$, then $Y>0.07$ and the outside lane is dense. Pick $j\in[3,7]$ with $jr\equiv n\bmod5$. Formula (5) gives $L_j<0.35$ and $U_j>1.05$.
* **$d=4$.** Here $r$ is odd and two outside terms hit the target residue. If $X>0.05$, the dense 0-lane's intercept is at most $0.8-8X$, less than the leftover $1-2(0.4-4Y)=0.2+8Y$. If $X\le0.05$, then $Y>0.06$, and (5) with $j=6$, $g=4$ gives $L_6<0.96$, $U_6>1.44$.
* **$d=3$, $X\le13/300$.** $Y>1/15$, so the outside lane is dense; $3r=6r=0\bmod3$. In (5) we have $L_3<1$, $U_6>1$. If $U_3<1$ then $L_6=2U_3-6W<1$ (since $W=3Y>0.2$). If $U_3$ is exactly 1 in the normalized limit the same $6$-fold alternative has strict slack. Thus use three or six terms.
* **$d=3$, $X\ge13/300$.** The gcd of $B_0$ is $3,6$, or $9$. For $g=3$, $\kappa\le3$; the intercept is at most $0.8$ if $\kappa\le2$ and at most $2.4-12(3X)\le0.84$ otherwise. For $g=6$, or $g=9$ dividing $n$, the dense lane also reaches $n$. Hence only $g=9\nmid n$ remains. The 0-lane dense intercept is at most $0.8-18X\le0.02$. By $X\le0.4/9$, the outside lane has $Y>0.11-0.4/9>0.0655$. Among its three possible residues modulo 9, at least two have points below $0.32n$ in linear abundance: if not, the capacity is at most $0.32/9+3(0.4-0.32)/9+o(1)=0.06222\ldots$. Three outside elements, with zero, one or two choices from the second such residue, hit the desired target residue modulo 9 and leave at least $0.04n$. Fill the remainder from the 0-lane.

## 4. Common residue step $d=2$

Here $B_0$ is even, $B_1$ odd and the target is even. First suppose $Y\le7/120$, so $X>31/600>0.04$. The gcd of $B_0$ is one of $2,4,6$ since $M\le0.4n$. By (3) this track is dense in its actual gcd progression, with $C_1\le0.08g$ and a fixed long block reaching above $n$. Gcd $2$ or $6$ would hit $n$ directly. For gcd $4$, sharpen $C_1\le0.8-8X$. Each of the two odd classes modulo 4 must start at or above $(0.1+4X)n-o(n)$; otherwise two copies of a lower odd term from that class leave a multiple of 4 above the intercept. Thus $Y\le0.15-2X+o(1)$ and $K<0.11$, impossible.

Now $Y>7/120$. The difference gcd of the odd track is $2,4$, or $6$. It is dense in that progression by (3). Gcd $4,6$ are covered by six terms, using $n\equiv6\bmod12$ and (5). For gcd $2$, put $W=2Y>7/60$ and let $a,b$ be the odd endpoints. If $U_4\le1$ then $a\le0.25-W$, and the blocks for $j=4,6,8,\ldots$ overlap with strict slack:
$$
 L_{j+2}-U_j=2a-(j-4)(b-a)-4W<0.
$$
In particular some even fold at most 12 hits $n$ (including the normalized endpoint case $U_4=1$). Thus by (5), avoidance requires $L_4\ge1$, or $a+b\ge0.5+W$. Since $a\le0.4-W$, $b\le0.4$, we get $W\le0.15$. Reflect the 2-fold odd block about $n$: the even semigroup generated by $B_0$ must avoid the interval from
$$
 L=1-2a-2W\le0.8-4W
 \quad\text{to}\quad
 U=1-2b+2W\ge0.2+2W.
\tag{6}
$$
This is a genuine interior interval, so $B_0$ has maximum at most $Ln+o(n)$; its even progression needs only to hit any one multiple of its gcd inside this interval.

If $X>0.04$, (3) makes $B_0$ dense in its actual gcd $g$. Its left intercept is bounded by $\min(0.08g,2(L-gX))<U$: for $g\le4$ use the first bound, and for $g\ge6$ use $L\le1/3$ and $X>0.04$. If $X\le0.04$, then $W>0.14$ and $gX\ge2X>0.22-W$, while $\frac{L}{gX}\le\frac{0.8-4W}{0.22-W}\le3$. Only $\kappa=1,2,3$ are possible, and their respective left intercepts are less than
$$
 1.16-6W,\qquad 1.88-10W,\qquad 2.16-12W.
$$
All are at most $0.2+2W$ for $W\ge0.14$. The strict excess of $K$ over $0.11$ supplies strict slack. In both cases a fixed sufficient fold of $B_0$ extends past $U$ (e.g. 48: its maximum is at least $gX>0.07$ and $\kappa\le3$ in the latter case). Choose an even multiple of $g$ strictly inside (6) and above the left intercept, and complete it by two odd terms. This final contradiction excludes the $d=2$ two-track branch.

## 5. Open branches

This argument concerns the **true middle** $q=4,c=0.4$, not the first seam $c=1/3$. It neither proves $0.11$ as an unrestricted upper bound nor settles the candidate difference between $5\mid n$ and $5\nmid n$. The unrestricted one-dimensional Freiman model is still open; in dimension two, three tracks with collisions modulo a step at most 6 and two tracks with no nontrivial common congruence step remain. Replacing the Freiman-2 lift by a Freiman-3 lift automatically removes the triple-height collision, but is not justified if that lift loses dimension. None of the conclusions relies on a numerical scan.
