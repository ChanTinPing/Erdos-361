# JSP-000299: Apéry profile constraints force linear multiplicity in interior extremizers

Let \(S\) be a numerical semigroup with Frobenius number \(n\), and let \(a=\min(S\setminus\{0\})\) be its multiplicity. Put
\[
d_*=d_*(a,n)=\min\{d:d\mid a,\ d\nmid n\}.
\]
This exists since \(a\nmid n\); it is a prime power (a coprime proper factorization of a smaller forbidden divisor would force that divisor to divide \(n\)). For each fixed integer \(\ell\ge4\), let \(c=2/\ell\), \(E=\lfloor cn\rfloor\). We prove the uniform finite inequality
\[
\boxed{
|S\cap[1,E]|
\ \le\
\frac{2n}{\ell^2}\left(1+\frac{\ell-2}{d_*}\right)
+\frac{3a}{8}+1 .
}
\tag{1}
\]
It yields a genuine structural reduction in the unresolved middle, without claiming the final spectrum there. In particular for \(c=2/5\), along targets with \(\operatorname{snd}(n)\to\infty\), every asymptotically extremal semigroup has \(a/n\ge 2/225-o(1)\): small-multiplicity semigroups cannot attain even the interval lower bound. The same applies on some fixed neighborhood of this cap (with weaker positive constants). The earlier distinct-to-semigroup transfer is valid at the \(o(n)\) precision needed to connect the reduction to the original problem. There is no new Lean formalization.

## 1. An Apéry distribution and a multi-level Kneser bound

For each residue \(j\bmod a\), let \(w_j\) be the least member of \(S\) of that residue, so the full residue contribution to \(S\) is \(w_j+a\mathbb Z_{\ge0}\). Define \(R(t)=\{j\bmod a:w_j\le tn\}\), \(v(t)=|R(t)|/a\) for \(t\ge0\). In particular \(0\in R(t)\).

For any nonnegative \(t_1,\ldots,t_\ell\) with total at most 1, let \(X=R(t_1)+\cdots+R(t_\ell)\) in \(\mathbb Z/a\mathbb Z\). **The target residue \(n\bmod a\) is missing from \(X\).** Otherwise choose witnesses \(w_{j_i}\) for the summands of a target-residue representation; their sum is in \(S\), at most \(n\), and congruent to \(n\) modulo \(a\). The nonnegative difference is a multiple of \(a\), hence also in \(S\), implying \(n\in S\), impossible.

Let \(H\) be the stabilizer of \(X\), with index \(d=[\mathbb Z/a\mathbb Z:H]\). The subgroup \(H\) consists exactly of the classes divisible by \(d\). Since \(0\in X\) and \(X+H=X\), it contains \(H\). If \(d\mid n\), this includes \(n\bmod a\), impossible. Thus \(d\ge d_*\). In addition \(X\) omits the **entire** target coset of \(H\), so \(|X|\le a-|H|\). The finite [Kneser addition theorem](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/a/6387/files/2017/08/Kneser-167tfeu.pdf#page=2), iterated in the quotient by \(H\), gives
\[
|X|\ \ge\ \sum_{i=1}^{\ell}|R(t_i)+H|-(\ell-1)|H|
\ \ge\ a\sum_{i=1}^{\ell} v(t_i)-(\ell-1)|H| .
\]
For clarity, in that quotient the full sumset is aperiodic, hence so is each of its partial sums (a period of a partial sum is a period of the full sum). The aperiodic two-set inequality may therefore be iterated. Combining both bounds and \(|H|/a=1/d\) gives
\[
\sum_{i=1}^{\ell} v(t_i)\le1+(\ell-2)/d_* .
\tag{2}
\]
The index of the stabilizer may vary with the tuple; the bound in terms of \(d_*\) is uniform.

## 2. Exact uniform intensity for the averaging, and rounding

For \(c=2/\ell\) construct \(\ell\) random coordinates in \([0,c]\) with sum exactly 1 and total marginal intensity \((\ell/c)\,dt\) on \([0,c]\). For even \(\ell\), use \(\ell/2\) pairs \((U,c-U)\) with \(U\) uniform on \([0,c]\). For odd \(\ell\), use \((\ell-3)/2\) such pairs and one triple
\[
V,\quad c/2+V,\quad c-2V,\qquad V\text{ uniform on }[0,c/2].
\]
The triple has sum \(3c/2\). Its first two coordinates are **not** individually uniform on \([0,c]\): one is uniform on each half, giving combined density \(2/c\) on the whole interval. The third contributes density \(1/c\). Thus it has the claimed combined intensity. Averaging (2) over the coordinates yields
\[
\int_0^c v(t)\,dt\le \frac{c}{\ell}\bigl(1+(\ell-2)/d_*\bigr)
=\frac{2}{\ell^2}\bigl(1+(\ell-2)/d_*\bigr).
\tag{3}
\]

For each active residue \(j\), the integer progression count up to \(E\) exceeds the real length \((E-w_j)/a\) by \(1-\{(E-w_j)/a\}=1-((E-j)\bmod a)/a\). These corrections are distinct values of the grid \(\{1,1-1/a,\ldots,1/a\}\) across residues. There are at most \(a/2\) active residues: because \(2E\le n\), the sets \(R(E/n)\) and \(n-R(E/n)\) are disjoint by the target-residue argument. The sum of at most the largest \(a/2\) corrections is \(\le3a/8+1\). The sum of the real lengths equals \(n\int_0^{E/n}v(t)\,dt\). Removing the point 0 if counted, and applying (3), proves (1).

## 3. Implications for the unresolved regimes

If \(\operatorname{snd}(n)\to\infty\), then \(d_*\ge\operatorname{snd}(n)\to\infty\). At \(c=2/5\), the open interval \((n/4,n/3)\) lies below the cap and avoids \(n\) even with repetitions: up to three terms sum below \(n\), and at least four sum above it. The semigroup it generates, with all integers above \(n\) adjoined, therefore has Frobenius number \(n\) and contributes \(n/12-O(1)\). Since \(2/5^2=2/25=.08<1/12\), any semigroup within \(o(n)\) of the optimum satisfies
\[
\frac an\ \ge\ \frac83\left(\frac1{12}-\frac2{25}\right)-o(1)
=\frac2{225}-o(1).
\]
In particular its Frobenius depth \(\lceil(n+1)/a\rceil\) is bounded (eventually at most 113). This is a restriction on the genuine extremal search, not merely on a test family. It does not control the full space of length-\(a\) Apéry words at that bounded depth.

More generally, for even \(\ell=2m\ge4\), use the open interval \((n/(m+1),n/m)\), whose rate \(1/[m(m+1)]\) exceeds \(2/\ell^2=1/(2m^2)\). For odd \(\ell=2m+1\ge5\), use \((n/(m+2),n/(m+1))\); its rate \(1/[(m+1)(m+2)]\) exceeds \(2/\ell^2\) because \((2m+1)^2-2(m+1)(m+2)=2m^2-2m-3>0\). In each case the interval avoids with repetitions for the same adjacent-length reason. Thus the linear multiplicity restriction holds for all these caps. The counting function and these fixed-interval lower bounds change by at most the amount of a change in cap, up to \(O(1)\), so the strictly positive gaps persist on fixed neighborhoods.

For the fixed \(\operatorname{snd}(n)=4\) class at \(c=2/5\), if an asymptotically extremal semigroup instead has \(a=o(n)\), (1) forces \(d_*\le12\) eventually: the multiples-of-4 lower construction has rate \(1/10=.10\), whereas \(2/25+6/(25d_*)<1/10\) for \(d_*>12\). If additionally \(5\nmid n\), the mod-5 high-tail lower construction (use residue \(-n\), strictly above \(n/4\)) has rate \(11/100=.11\) and forces \(d_*\le8\) by the same inequality. Thus at this cap a small-multiplicity extremizer must be in a bounded list of target-nondividing prime-power quotient classes; it need not be generated by that quotient modulus itself.
