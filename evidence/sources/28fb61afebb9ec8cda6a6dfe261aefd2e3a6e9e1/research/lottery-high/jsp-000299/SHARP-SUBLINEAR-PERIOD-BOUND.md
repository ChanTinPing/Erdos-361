# JSP-000299: the complete q=4 sublinear-period upper bound at c=2/5

Let $n\equiv6\bmod12$, $S$ be a numerical semigroup of Frobenius number $n$, $a=\min(S\setminus\{0\})$, and $w_x$ be its Apéry minima modulo $a$. Put
$$
 \Phi=\frac1a\sum_{x\bmod a}(2/5-w_x/n)_+.
$$
Then
$$
 \boxed{\Phi\le 11/100,\qquad
   \Phi\le 1403/12800=0.109609375\quad\text{if }5\mid n\text{ or }5\nmid a.}
\tag{1}
$$
In particular the original semigroup count is at most $0.11n+3a/8+1$, with the improved leading coefficient in the second case. This closes the **$a=o(n)$** upper bound at $0.11$, including a strict gap below it when $5\mid n$. It neither bounds the original distinct extremum by $0.11n+o(n)$ without an assumption on the optimized semigroup nor proves the fixed least-nondivisor limit. A separate short shifted Lev argument below supplies an upper endpoint on any remaining linear-multiplicity counterexample.

## 1. Common setup

Write $b_x=\min(1,w_x/n)$; these heights are subadditive with $b_0=0$ and $b_r=1$ for $r=n\bmod a$. They have the same savings at $c=2/5$. The distribution $v(t)=|\{x:b_x\le t\}|/a$ at $0\le t\le c$ is exactly the Apéry distribution. Use the stratified five-level coupling: $\sum_{i=0}^4T_i=1$, $T_i$ is uniform marginally on $[0.08i,0.08(i+1)]$, and
$$
 \mathbb E\sum_i v(T_i)=12.5\Phi.
\tag{2}
$$
For every tuple the five-layer sumset omits $r$: the Apéry witnesses at these thresholds are at most $n$ in total and can be padded by $a$ if they have the target residue. Let $H$ be its stabilizer of index $d$, and $P_i$ the layer images in the quotient. Then $d\mid a$, $d\nmid n$, and Kneser yields
$$
 \sum_i |P_i|\le d+3,\qquad \sum_i v(T_i)\le1+3/d.
\tag{3}
$$
In the normalized units of one $H$-coset the total fiber deficiency is
$$
 \sum_i |P_i|-d\sum_i v(T_i).
\tag{4}
$$
In particular, a zero fiber of density at most $1/2$ increases (4) by at least $1/2$. If a zero fiber of a layer of threshold $t$ has density greater than $1/2$, its self-sum fills $H$, so $\beta_H:=\max_{x\in H} b_x\le2t$. For any quotient class $j$ put $p_j=\min_{x\in j+H}b_x$. The quotient minima are subadditive and $p_{\bar r}\ge\delta:=1-\beta_H$: for any $x$ projecting to $\bar r$ we have $1=b_r\le b_x+b_{r-x}\le b_x+\beta_H$. Thus the minima capped at $\delta$ have the exact quotient target height $\delta$ and upper bound the original savings when lifted.

## 2. Quotient estimates

**Index 4.** By the index-4 pairing estimate,
$$
 \Phi\le \frac{c+(c-\beta_H)_+}{8}
       +\frac{(c-1+\beta_H)_+}{4}
       +\frac{(c-(1-\beta_H)/2)_+}{4}.
$$
It is at most $0.1$ for $\beta_H\le0.6$ and equals $3\beta_H/8-1/8$ above that threshold. Fix a comparison $\theta\in[1403/12800,11/100]$ and suppose $\Phi>\theta$. Then $\beta_H>\beta_4:=(\theta+1/8)/(3/8)$. As the nested $P_i$ omit the target 2 in their joint sum, no $P_i$ contains 2 and at most one $P_i$ contains an odd class (otherwise nesting lets us select the same odd class twice). The first four $P_i$ are therefore singleton. Since $T_2\le0.24<\beta_4/2$, the first three zero fibers must be at most half full. Formula (4) gives $\sum_i v(T_i)\le(7-1.5)/4=11/8$. If $T_3\le\beta_4/2$ then all four singleton fibers are at most half full and the stronger bound $5/4$ holds.

**Index 8.** Normalize the target in $\mathbb Z/8$ to 2 using a unit. In a quotient potential of target height $\delta\ge0.8$, classes 1 and 5 have height at least $\delta/2$, and class 2 is inactive. Of classes 3 and 7 at most one is active; of 4 and 6 at most one is active, as each pair sums to the target. If an odd class 3 or 7 is active together with class 4, their two costs add to at least $\delta-c\ge0.4$ (twice the odd class plus 4 gives the target). If it is active together with class 6, their costs add to at least $\delta/6+\delta/3\ge0.4$. At most two nonzero classes can contribute, and these cases give quotient savings at most $0.1$. Now if $d=8$ and $\sum_i v(T_i)>21/16=(11-0.5)/8$, (4) is less than one half, so the earliest zero fiber is more than half full. Then $\beta_H\le0.16$, and $\delta\ge0.84$ gives $\Phi\le0.1$, contradiction. Hence index 8 contributes at most $21/16$ to the sum in (2).

**Index 7.** If $\sum_i v(T_i)>19/14=(10-0.5)/7$, the same earliest-fiber argument gives $\beta_H\le2T_0$. For $T_0\le 7\theta-0.7$, this gives $\delta\ge2.4-14\theta>0.8$. The prime-period rank formula with target height $\delta$ therefore bounds the savings by
$$
  \frac1{7}\max_{0\le k\le6}\left((k+1)c-\frac{\delta k(k+1)}{12}\right)
  =\frac{1.2-\delta/2}{7}\le\theta.
$$
The maximum is at $k=2$ because differences are $c-k\delta/6$. This contradicts $\Phi>\theta$. Thus the tuple contribution is at most $19/14$ on $T_0\le7\theta-0.7$, and at most $10/7$ on the rest by (3).

**Index 5.** Here use $\theta=0.11$. We first prove that $\beta_H\le7/13$ implies $\Phi\le0.11$. Label the quotient so the target class is 4, and put $\delta=1-\beta_H\ge6/13$. For each class let $F_j(t)$ be the density in that single class with height at most $t$, and $D_j=F_j(c)$. The normalized class contributions are their integrals, to be divided by 5 after addition. Quotient subadditivity and the lower bound $\delta$ on the target minimum give minimum heights $\delta/4,\delta/2,\delta/3,\delta$ in classes $1,2,3,4$, respectively; class 4 is inactive. Since $1+3$ is the target and $2c<1$, the pigeonhole principle gives $D_1+D_3\le1$ and $D_2\le1/2$. Thus class 2 contributes at most $(c-\delta/2)_+/2$.

For class 1 let $m=\delta/4>0.1$. Whenever $t+u<0.5$, $F_1(t)+F_1(u)>1$ would fill all of class 2 in the sum of those two layers, and repeating that sum would then hit the original target with cost strictly below 1. Thus on $[m,0.5-m]$ its integral is at most $(0.5-2m)\min(D_1,1/2)$ (integrate the reflected pair inequality; use a vanishing one-sided shift if necessary). Its remaining integral up to $c$ is at most $(m-0.1)D_1$. Class 3 contributes at most $(c-\delta/3)D_3$. Maximizing the two-class estimate over $D_1+D_3\le1$:
* For $D_1\le1/2$, the bound increases with slope $\delta/12$.
* For $D_1\ge1/2$, its slope is $7\delta/12-1/2$.
Thus the combined contribution is bounded by $0.4-7\delta/24$ if $\delta\le6/7$, and by $0.15$ otherwise. The zero class contributes at most $c-\beta_H/2$ for $\beta_H\le c$ (pair $h$ with $y-h$ for a maximizer $y\in H$ and average); if $\beta_H>c$ the same pairing limits its savings to $c/2$.

For completeness the total of the four possible contributing classes is:
$$
\begin{array}{c|c}
\delta\in[6/13,0.6] & 0.8-13\delta/24\\
\delta\in[0.6,0.8] & 0.5-\delta/24\\
\delta\in[0.8,6/7] & 0.3+5\delta/24\\
\delta\in[6/7,1] & 0.55-(1-\delta)/2 .
\end{array}
$$
Each is at most $0.55$, proving the claim. Consequently if $\Phi>0.11$ then at $d=5$ we have $\beta_H>7/13>0.48$. Since $T_0,T_1,T_2\le0.24$, their zero fibers are all at most half full. By (3)–(4) the tuple contribution is at most $(8-1.5)/5=1.3$.

The remaining possible $d$ are at least 9 and give at most $4/3$.

## 3. Close the averaging contradiction

The bounds above are all at most the baseline $19/14$ except for:
* index 4 with $T_3>\beta_4/2$, contributing at most an additional $1/56$;
* index 7 with $T_0>7\theta-0.7$, contributing at most an additional $1/14$.

The marginal probabilities of those threshold events (not requiring that the indicated index occurs) are respectively $23/12-(50/3)\theta$ and $39/4-(175/2)\theta$. No independence is used. Hence
$$
 \mathbb E\sum_i v(T_i)
 \le\frac{19}{14}
 +\frac{23/12-(50/3)\theta}{56}
 +\frac{39/4-(175/2)\theta}{14}
 =\frac{1403}{672}-\frac{275}{42}\theta .
\tag{5}
$$
For the universal claim take $\theta=0.11$, for which this is $919/672<11/8=12.5\theta$. Contradiction to (2). If $d=5$ cannot occur (because $5\mid n$ or $5\nmid a$), take $\theta=1403/12800$, for which (5) equals $12.5\theta$, again contradicting $\Phi>\theta$. This proves (1). The cited Apéry rounding bound adds $3a/8+1$ to pass from $\Phi n$ to the integer count.

## 4. The remaining linear range is short

For any fixed-linear-excess counterexample to $0.11n$, put $C=S\cap[1,E]$, $K=|C|/n>0.11+\eta$, $x=a/n$, $y=\max(C)/n\le0.4$. It is important to apply Lev to the **shifted** set $C-a$, with diameter $D=y-x$, not to $\{0\}\cup C$. Its difference gcd $g$ is at most 3 by the interval capacity $D/(|C|/n)<4$, and $n$ is divisible by 2 and 3. Apply [Lev's fixed-fold interval theorem, Theorem 10(i)](https://arxiv.org/pdf/2110.03554#page=6) in this gcd. Write $W=gK$ and $\kappa=\lfloor((yn-a)/g-1)/(|C|-2)\rfloor$. Up to uniform $O(1/n)$, the $h$-fold interval for $h\ge2\kappa$ is
$$
 [hx+C_\kappa,\;hy-C_\kappa],\qquad C_\kappa=\kappa(2D-(\kappa+1)W),
$$
on the residue $ha\bmod g$. The endpoints below have slack, or give necessary weak inequalities in the normalized limit.

* $g=3$: $\kappa=1$, six terms have residue zero and fill $n$, since the left is at most $2.4-6W<1$ and the right at least $6W>1$. $g=2$: $\kappa=1$, use even $h$. The left of the fourfold block is at most $1.6-4W<1$. If its right is at most 1, then $x\le0.25-W$ since $y\ge x+W$. For $h=4,6,\ldots$ the gap from the right endpoint to the next left endpoint is $2x-(h-4)D-4W<0$. Thus either the first or one of the overlapping blocks hits $n$.
* $g=1,\kappa=1$: the threefold block starts at $2y+x-2K<1$, and the gap to the next interval is $x-(h-4)D-4K$. For $h=3$ this is $y-4K<0$, and for every $h\ge4$ it is smaller. These intervals connect to arbitrarily large numbers.
* $g=1,\kappa=2$: the fourfold interval starts at $4y-6K<1$ and ends at $4x+6K$. Thus avoidance forces $4x+6K\le1$, so $x<0.085$. From the fifth block onward consecutive intervals overlap (the gap is $x+(8-h)D-12K<0$ since $D\le3K$ and $h\ge5$). The necessary gap condition also gives $4y+x-6K\ge1$.
* $g=1,\kappa=3$: $D\ge3K+o(1)$, so $x<0.07$. Larger $\kappa$ is impossible.

Combining (1) with these facts, all remaining fixed-excess cases have **linear** multiplicity with $a/n<0.085$ in the normalized limit. When $5\mid n$, even attaining $0.11n-o(n)$ forces $a/n\ge1/960-o(1)$ by the improved bound and rounding. None of this rules out that remaining linear range. The independent sharp liminf for highly divisible targets concerns $\operatorname{snd}(n)\to\infty$, not fixed $q=4$.
