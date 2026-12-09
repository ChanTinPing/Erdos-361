# JSP-000299: the exact lower limits at every cap 2/s and 1−2/s

Let \(s\ge4\) be an integer, \(f_c(n)=F(n,\lfloor cn\rfloor)\) the original prescribed distinct-sum extremum, and put
\[
\beta(s)=
\begin{cases}
1/[r(r+1)],&s=2r\text{ even},\\
1/10,&s=5,\\
3/56,&s=7,\\
4/[(s+1)(s+3)],&s\ge9\text{ odd}.
\end{cases}
\]
Then
\[
\boxed{\liminf_n f_{2/s}(n)/n=\beta(s),\qquad
\liminf_n f_{1-2/s}(n)/n=\beta(s)+\tfrac12-\tfrac2s.}
\tag{1}
\]
In both cases this is a limit along every sequence with \(\operatorname{snd}(n)\to\infty\). This answers the liminf part of [Matijasevick Problem 9.3](https://arxiv.org/html/2611.17205v1#S9) for an infinite family of caps. The full limit set in general and the arbitrary-cap liminf remain open. No Lean claim is made.

For even \(s\), these caps are the reciprocals and their mirrors, covered by the full reciprocal spectra. The odd cases \(s=5,7,9\) are the already established two-fifths, two-sevenths, and two-ninths calculations. We prove the uniform family \(s=2m-1,\ m\ge6\) here. The short last-layer proof replaces separate large-multiplicity analysis.

## 1. Formulation, construction, and two input inequalities

Fix \(m\ge6\), write \(s=2m-1\), \(c=2/s\), \(\lambda=1/[m(m+1)]\), \(E=\lfloor cn\rfloor\). The interval of integers \((n/(m+1),n/m)\) is under this cap and has \(\lambda n-O_m(1)\) points. It avoids \(n\) even with repetitions, since at most \(m\) members sum below \(n\) and at least \(m+1\) above it. Its generated semigroup with all integers above \(n\) adjoined proves the universal lower bound.

For a numerical semigroup \(S\) of Frobenius number \(n\), put \(a=\min(S\setminus\{0\})\), \(\alpha=a/n\), \(K=|S\cap[1,E]|\), and \(d_*=\min\{d:d\mid a,\ d\nmid n\}\ge\operatorname{snd}(n)\). We show
\[
K\le\lambda n+O_m(n/d_*+1).
\tag{2}
\]
This bound does not even require \(n\) to be even.

Let \(w_j\) be the Apéry minima modulo \(a\), \(R(b)=\{j:w_j\le b\}\), and \(x_i=|R(E-i a)|/a\). The exact identity \(K+1=\sum_{i\ge0}|R(E-i a)|\) and the discrete Kneser rule from the two-fifths proof will be used. Precisely, if \(c/(L+1)\le\alpha\le c/L\) and \(\alpha\) is bounded below in terms of \(m\), then
\[
K\le a\sum_{i=0}^{L-1}x_i+O_m(1).
\tag{3}
\]
Indeed layers \(i\ge L\) have thresholds \(\le a\), so they contain at most one residue and there are \(O_m(1)\) nonempty such layers. A tuple of \(T\ge2\) layers \(i_1,\ldots,i_T\), of index sum \(J\), obeys
\[
T c-\alpha J\le1+\alpha
\quad\Longrightarrow\quad
\sum_{j=1}^T x_{i_j}\le 1+\frac{T-2}{d_*}+\frac{T}{a}.
\tag{4}
\]
For this finite rounding convention, decrease each integer threshold \(E-i_j a\) by 1, deleting at most one residue and still containing residue 0 in the bands where used. A corresponding sum of Apéry witnesses with residue \(n\bmod a\) would total strictly less than \(n+a\) and hence be at most \(n\), allowing padding by copies of \(a\) to reach \(n\). Thus the sumset misses that residue. It contains zero, so its stabilizer, the subgroup of multiples of its index \(d\mid a\), cannot have \(d\mid n\). The full target coset is absent, and combining the Kneser lower bound with this missing coset gives \(1+(T-2)/d_*\) before restoring deletions. This proves (4).

For the bottom region
\[
0\le\alpha\le \alpha_0:=\frac83\left(\lambda-\frac2{s^2}\right),
\]
the Apéry averaging theorem gives \(K/n\le 2/s^2+3\alpha/8+O_m(1/d_*+1/n)\le\lambda+O_m(1/d_*+1/n)\). Here \(0<\alpha_0<c/2\) since \(m\ge6\). The subsequent layer counts are bounded in terms of \(m\).

## 2. Balanced integer-index tuples cover all bands with at least three layers

On the \(L\) integer indices \(0,\ldots,L-1\), for any \(T\ge2\) one can choose \(T\) jointly distributed indices, each individually uniform, with total at least \(\lfloor T(L-1)/2\rfloor\). For even \(T\), take reflected pairs \(i,L-1-i\). For odd \(T\), use pairs and one triple, constructed as follows:

* If \(L=2k+1\), let \(i\) be uniform in \(0,\ldots,2k\). Use \(i\), \(j=(i+k)\bmod (2k+1)\) and \(3k-i-j\). The first two are uniform because one is a shift. For \(0\le i\le k\) the third runs through \(2k,2k-2,\ldots,0\); for \(k+1\le i\le2k\) it runs through \(2k-1,2k-3,\ldots,1\). Therefore each is uniform and the total is \(3k\).
* If \(L=2k\), use \(i\) uniform in \(0,\ldots,2k-1\) and \(j=(i+k)\bmod 2k\). In the first half choose the third as \(3k-2-i-j\) (it runs through the even indices), in the second as \(3k-1-i-j\) (it runs through the odd indices). Thus all marginals are uniform, and the totals are \(\lfloor3(L-1)/2\rfloor,\lceil3(L-1)/2\rceil\).

If each such tuple is admissible in (4), averaging yields \(\sum x_i\le L/T+O_m(1/d_*+1/a)\), so \(K/n\le\alpha L/T+O_m(1/d_*+1/n)\).

Take \(T=m+2\). Throughout an entire \(L\)-band the hardest lower endpoint is \(\alpha=c/(L+1)\). At that endpoint, with \(J\ge\lfloor T(L-1)/2\rfloor\), a sufficient condition for (4) is
\[
T(L+3)\le s(L+1)+1,
\tag{5}
\]
or with \(+2\) instead of \(+1\) if \(T(L-1)\) is even. Indeed substitute the least allowed \(J\); rounding it down by \(1/2\) adds \(1/[s(L+1)]\) to \(T c-\alpha J\). On increasing \(\alpha\), the left expression decreases relative to \(1+\alpha\). The inequality (5) is equivalent to \((m-3)L\ge m+6\), and the integral-index case relaxes that to \((m-3)L\ge m+5\).

For \(m\ge8,L\ge3\) (5) holds. For \(m=7,L\ge4\) it holds too, while \(L=3\) uses the integral equality \((m-3)L=m+5\). For \(m=6,L\ge4\), \(T=8\) is even and the integral condition holds. In every one of these cases \(\alpha\le c/L\) gives \(K/n\le c/(m+2)+O_m(1/d_*+1/n)<\lambda+O_m(1/d_*+1/n)\). The strict inequality follows from \(m+2>2m(m+1)/(2m-1)=c/\lambda\). In the remaining case \(m=6,L=3\), balanced \(T=7\) has threshold \(\alpha\ge3/88\) and rate \(\alpha(3/7)\le1/42\) up to \(1/18\). The balanced \(T=8\) starts at \(5/99<1/18\) and gives rate \(\le c/8=1/44<1/42\) through the upper end \(2/33\). This exhausts all \(L\ge3\).

## 3. Two layers: an endpoint bound fills the last part

Here \(c/3\le\alpha\le c/2=1/s\), and write \(x=x_0,y=x_1\). For \(m\ge7\), balanced \(T=m+1\) already applies from the band's lower end: its threshold \((3/s)/(1+\lfloor(m+1)/2\rfloor)\) is at most \(2/(3s)\). It gives \(K/n\le2\alpha/(m+1)+O_m(1/d_*+1/n)\le\lambda+O_m(1/d_*+1/n)\) when \(\alpha\le1/(2m)\). For \(m=6\) the same \(T=7\) starts at \(3/44\); before that, balanced \(T=6\) applies from \(1/44\) and its rate \(\alpha/3\) is at most \(1/42\) up through \(1/14>3/44\). This covers the lower part for all \(m\ge6\).

For \(\alpha\ge1/(2m)\), the actual early points \(P=S\cap[a,E-a]\) satisfy \(a y\le |P|+1\) by the definition of Apéry minima. The one-target endpoint-pair rule with \(k=s\) gives \(|P|\le n/s-a+O(1)\). Indeed no \(s\) terms from \(P\), even repeated, sum to \(n\), and the two distances to \(n/s\) across its containing interval \([a,E-a]\) are at most \(n/s-a\). (If the interval is empty or misses \(n/s\), the same upper bound is immediate or follows from the same endpoint rule.) Also \((m-1)x+y\le1+O_m(1/d_*+1/a)\) by (4), since for these \(m\) terms \(mc-\alpha\le1+\alpha\) when \(\alpha\ge1/(2s)\). Thus
\[
K/n\le \frac{m-2}{(m-1)s}-\frac{m-3}{m-1}\alpha+O_m(1/d_*+1/n).
\]
At \(\alpha=1/(2m)\) its main term differs from \(\lambda\) by \((5-m)/(2ms(m+1))\le0\), and it decreases with \(\alpha\). Both portions together settle the two-layer interval.

## 4. One layer, then arbitrary large multiplicity

For \(\alpha\ge c/2=1/s\), only \(x_0\) has more than one residue contributing to (3). Repeating this layer \(m\) times is admissible by (4): \(m c=1+1/s\le1+\alpha\). Hence for \(1/s\le\alpha\le1/(m+1)\),
\[
K/n\le \alpha/m+O_m(1/d_*+1/n)\le\lambda+O_m(1/d_*+1/n).
\]
Finally if \(a\ge n/(m+1)\), apply the same one-target endpoint rule with \(k=m\) directly to \(A=S\cap[1,E]\) (empty \(A\) is trivial). Its extrema are between \(a\) and \(E\), whence
\[
K\le\max(n/m-a,E-n/m)+O(1)\le\lambda n+O(1).
\]
Indeed \(1/m-1/(m+1)=\lambda\) and \(c-1/m=1/[m(2m-1)]\le\lambda\). This proves (2) over every \(\alpha\) without a multiplicity-gap argument.

## 5. Back to distinct subsets

The uniform semigroup transfer and complementary cap identity give a uniform \(o(n)\) gap from the semigroup optimum to \(F(n,E)\) and the reflection \(f_{1-c}(n)/n=f_c(n)/n+1/2-c+o(1)\). Thus (2) gives \(f_c(n)/n\to\lambda\) along every \(\operatorname{snd}(n)\to\infty\), and the universal lower construction forces the same liminf over all \(n\). Reflection handles the mirror. Together with the earlier pins this proves (1) for every \(s\ge4\).
