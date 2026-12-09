# JSP-000299: the exact second central transition

Let \(f_c(n)=F(n,\lfloor cn\rfloor)\) denote the original distinct subset-sum avoidance maximum. We prove
\[
 \liminf_n f_c(n)/n=
 \begin{cases}
 1/10,&2/5\le c\le59/140,\\
 c-9/28,&59/140\le c\le3/7.
 \end{cases}
\]
These are also limits on every sequence with \(\operatorname{snd}(n)\to\infty\). At complementary caps \(1-c\), add \(1/2-c\). This gives liminf values, not the remaining fixed-class spectra or Lean verification.

It suffices to prove the upper \(f_{59/140}(n)\le(1/10+o(1))n\) on deeply divisible sequences. The one-interval generated lower envelope supplies the lower for every \(n\), via \((n/6,n/5)\) or \((n/8,n/7)\) and the retained sum bands. Monotonicity extends the upper left to \(2/5\), and the fact that a unit cap change contributes at most one selected integer extends it right to \(3/7\). The uniform semigroup-to-distinct transfer and reflection are applied after the upper has been obtained for all numerical-semigroup multiplicities.

## Coverage index

Let \(S\) be a numerical semigroup of Frobenius \(n\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor(59/140)n\rfloor\). Use scaled units \(n/10\) and \(N=10,C=59/14,\beta=10a/n\).

| Range | Proof |
|---|---|
| One and two layers; very small multiplicity; outer ordinary layer cells | Partition and exact ordinary replay |
| Four layers and low five layers | Completed four-layer bound and five-layer transition |
| Remaining five layers | Same-phase deficit proof |
| Three layers, \(\beta\le17/14\) | Exact low multiplicities |
| Three layers, \(\beta\ge62/49\) | High multiplicity and centered mixed intervals |
| Three layers, \(17/14\le\beta\le62/49\) | The exact boxes and their structural residual branches below |

## The middle three-layer boxes

Suppose for contradiction that the scaled capped count is \(>1\) by a fixed positive amount along a deeply divisible sequence, and \(17/14\le\beta\le62/49\) in the limit. All finite-rounding and Kneser errors below are \(o(1)\), uniform within any of the finitely many boxes. Let \(m\) be the maximum of the earliest selected range \(P=S\cap[a,E-2a]\), in scaled units. Its size is \(>5/42\) up to negligible error by the two rows \((2x+y)\) and \((x+2y)\), the former evaluated at the shorter virtual third threshold \(N+\beta-2C\) and paying physical width. Thus \(m-\beta\ge5/42\). The variable modulus proof gives \([D,3]\) absent, \(D=135/28-3\beta/2\). Since any early point \(p\) has \(p+\beta\le C-\beta\le3\) and \(2p\) avoids the gap as well, \(m\) lies either below \(D/2\) or in \([3/2,D-\beta]\).

A second useful absence is
\[
 [3/2,\beta+8/21]\cap S=\varnothing.
\]
To see it, use a hypothetical selected \(b\) in that interval as modulus, hence at most two relevant layers because \(\beta+2b\ge C\). Its \(2x_0+x_1\) row gives total \(\le b/2+F(C-b)/2+o(1)\), where \(F(t)\) now denotes the scaled physical \(S\)-count below \(t\). Set \(t=C-b\). Four copies of the usual modulus-\(a\) sublevel at \(t\) give \(F(t)\le\beta/4+F(t-\beta)+o(1)\), since \(4t\le N+\beta\). The four-fold sum of the physical set in \([\beta,t-\beta]\) misses \(N-3b\). The endpoint rule, at center \((N-3b)/4\), gives the whole-count upper
\[
 \max\{5/4+b/8-3\beta/8,\ C/2-5/4+3(b-\beta)/8\}+o(1)\ \le1+o(1).
\]
For the first term use \(b\le\beta+8/21\le3\beta-2\); for the second substitute \(C=59/14\). This proves the absence.

The middle box checker uses both absent intervals and the earliest maximum \(m\), as well as all six actual semigroup moduli \(a,m,2a,a+m,2m,3a\) (discarding those above the cap when unhelpful). For a modulus with scaled range \([\gamma_0,\gamma_1]\), the physical prefix count \(K(t)\) gives lower and upper bounds on its normalized residue **count** by \(K(t)-K(t-\gamma_0)\) and \(K(t)-K(t-\gamma_1)\), respectively; this is simply subtraction of the translate by the actual selected modulus. The cutoff errors are negligible. Monotonicity of the true relative residue counts gives the corresponding rows, and Kneser rows of total threshold at most \(N+\gamma_0\) have bound \(\gamma_1+o(1)\). Every row used is thus necessary for the original semigroup. A solver locates a positive linear combination of these rows; the checker verifies it using exact rational arithmetic, including a correction for any tiny negative coefficient from rationalizing the candidate dual. A checked bound \(\le1\) is therefore rigorous and does not require trusting numerical optimality.

The initial \(1/84\) partition has 113 feasible boxes; 94 verify. Splitting the other 19 into \(1/168\) boxes gives 71 feasible boxes; 48 verify. The 23 remaining boxes are all checked by integer inequalities to satisfy \(m\le61/42<3/2\) and \(m-\beta<2(5/42)\). They are in the low-only branch. Those at \(\beta\le5/4\) are covered by the residual interval-capacity argument, and those at \(\beta\ge5/4\) by the low-only centered extension. No borderline optimization box is left as a numerical assumption.
