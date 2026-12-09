# JSP-000299: exact liminf for every real cap below 1/6 and their mirrors

Write \(F(n,E)\) for the largest size of a subset of \([1,E]\) avoiding \(n\) as a sum of distinct elements and \(f_c(n)=F(n,\lfloor cn\rfloor)\). For every fixed real \(0<c<1/6\), put \(m=\lceil1/c\rceil\ge8\) and
\[
B(c)=\max\left\{\frac1{m(m+1)},\,c-\frac1m\right\}.
\]
Then
\[
\boxed{\liminf_n f_c(n)/n=B(c),\qquad
\liminf_n f_{1-c}(n)/n=B(c)+\tfrac12-c.}
\tag{1}
\]
These are limits on **every** sequence with \(\operatorname{snd}(n)\to\infty\). This gives the liminf part of [Matijasevick Problem 9.3](https://arxiv.org/html/2611.17205v1#S9) on two real open intervals, not just at the caps of numerator two. It does not determine the full spectrum or all caps.

In fact, for a numerical semigroup \(S\) of Frobenius number \(n\), multiplicity \(a\), \(d_*=\min\{d:d\mid a,\ d\nmid n\}\), and \(E=\lfloor cn\rfloor\), we prove
\[
|S\cap[1,E]|\le B(c)n+O_m(n/d_*+1).
\tag{2}
\]
The bound is uniform over \(1/m\le c<1/(m-1)\) for fixed \(m\ge7\), with no parity requirement on \(n\).

## 1. Lower bounds and the one cap that needs the upper bound

The integers of \((n/(m+1),n/m)\) all lie below the cap. No number of them sums to \(n\), even with repetition: \(m\) or fewer are strictly below, \(m+1\) or more strictly above. They give \(n/[m(m+1)]-O(1)\) points. Likewise the integers of \((n/m,n/(m-1))\) up to \(E\) give \((c-1/m)n-O(1)\) points. Both choices generate numerical semigroups avoiding \(n\) after adjoining every integer \(>n\). Their larger bound supplies \(B(c)n-O(1)\) for every \(n\).

Set \(\lambda=1/[m(m+1)]\) and \(c_0=1/m+\lambda=(m+2)\lambda\). This is strictly between \(1/m\) and \(1/(m-1)\). To prove (2), it suffices to bound the semigroup count at just \(E_0=\lfloor c_0n\rfloor\) by \(\lambda n+O_m(n/d_*+1)\). Monotonicity gives this bound at caps below \(c_0\). Above \(c_0\), at most \(E-E_0\le(c-c_0)n+1\) more points are possible, which gives \(\lambda+c-c_0=c-1/m\). From now on \(E=E_0\) and \(c=c_0\).

## 2. Continuous start and enlarged discrete count

Put \(\alpha=a/n\). The proof of the continuous Apéry averaging bound works with \(\ell=\lfloor2/c\rfloor\) coordinates in \([0,c]\): its pairs and, when needed, triple have total \(\ell c/2\le1\). Their combined marginal intensity is \((\ell/c)\,dt\), and the same counting estimate gives
\[
|S\cap[1,E]|/n\le c/\ell+3\alpha/8+O_m(1/d_*+1/n).
\]
Here \(c/\ell\le1/[2(m-1)^2]<\lambda\) since \(m\ge7\). Thus the small region \(\alpha\le\eta_m\) is covered with some fixed positive \(\eta_m\). For the rest we can assume \(\alpha\ge\eta_m\), so there are boundedly many nonnegative Apéry layers.

For any integer cutoff \(b\), write \(R(b)\) for the residues modulo \(a\) whose Apéry minima are at most \(b\). The exact count through an integer cap \(D\) is \(\sum_{j\ge0}|R(D-ja)|-1\). We also use the enlarged-window Kneser rule: for nonnegative integer thresholds of total strictly below \(n+a\), their sublevel-set sum misses \(n\bmod a\), since any corresponding witnesses would sum to at most \(n\) in that residue and could be padded by copies of \(a\). Its stabilizer \(H\) has index \(d\ge d_*\): the sum contains 0 and hence \(H\), which cannot contain the target. Since the full target coset is absent, Kneser then bounds the sum of their cardinalities by \(a+(T-2)a/d_*\) for \(T\) layers.

## 3. Multiple layers: two summand budgets

Suppose \(\eta_m\le\alpha\le c/2\). Choose \(L\ge2\) with \(c/(L+1)\le\alpha\le c/L\). The sole exceptional pairing \(m=7,L=2\) is verified in the two-layer appendix, which gives exactly \(K/n\le\lambda+O(1/d_*+1/n)\) at this crossing cap. For every other pair \((m,L)\), use the balanced integer-index coupling: for any exact tuple length \(T\ge2\), each index is uniform on \(\{0,\ldots,L-1\}\), and every tuple's total index is at least \(J=\lfloor T(L-1)/2\rfloor\).

For \(T\in\{m+1,m+2\}\) truncate the cap to
\[
E'=\min\left(E,\left\lfloor\frac{n+(J+1)a-1}{T}\right\rfloor\right).
\tag{3}
\]
All included threshold bounds \(E'-ja,\ 0\le j<L\), are nonnegative for large \(n\). Indeed \(E\ge La\) because \(La\le cn\) and \(La\) is an integer. For the other cap in (3),
\[
\alpha\big(T(L-1)-(J+1)\big)
\le \alpha T(L-1)/2
\le cT/2
\le(m+2)/(2(m-1))<1.
\]
Thus it exceeds \((L-1)a\) with fixed linear slack. Some included layers may have only residue 0, which does not affect the count or the sumset argument. All later nonnegative layer bounds are at most \(a\), so contribute at most one residue each.

Each balanced tuple at \(E'\) has total threshold at most \(TE'-Ja<n+a\). Average the enlarged-window Kneser inequality over such tuples, count the first \(L\) layers, and add at most \(E-E'\) selected points. The resulting bound, writing \(K=|S\cap[1,E]|\), is
\[
K/n\le
\frac{\alpha L}{T}
+\left(c-\frac{1+(J+1)\alpha}{T}\right)_+
+O_m(1/d_*+1/n).
\tag{4}
\]
We choose \(T\) by comparing \(\alpha\) with \(\alpha_*=(m+1)\lambda/L=1/(mL)\):

* If \(\alpha\le\alpha_*\), take \(T=m+1\). When the positive part in (4) vanishes the bound is already \(\lambda\). Otherwise the first two terms equal \(c-(1+\alpha(J+1-L))/T\). Since \(T\ge8\), \(J\ge4(L-1)\) and \(J+1-L\ge L+1\). Thus \(\alpha\ge c/(L+1)\) gives \(\alpha(J+1-L)\ge c\). The main bound is at most \(c-(1+c)/(m+1)\le c-1/m=\lambda\), using \(c\ge1/m\).
* If \(\alpha\ge\alpha_*\), take \(T=m+2\). Without the positive part, \(\alpha L/T\le c/T=\lambda\). With it, \(J+1-L\ge2L\): if \(T\ge10\) this follows from \(J\ge5(L-1)\) for every \(L\ge2\), and if \(T=9\) we have \(L\ge3\) and can use \(J\ge4(L-1)\). Hence \(\alpha(J+1-L)\ge2/m\) and the main bound is at most \(c-(1+2/m)/(m+2)=c-1/m=\lambda\).

Together with the one linked exception, this treats all \(L\ge2\) without a table of cases depending on the real cap.

## 4. A truncated single layer

Suppose that \(c/2\le\alpha\le1/(m+1)\). Set
\[
E'=\min\left(E,\left\lfloor\frac{n+a-1}{m}\right\rfloor\right).
\]
Every positive point of \(S\) in \([1,E']\) is at least \(a\), and \(E'\le E\le2a\). There is at most one point per residue, apart from possible endpoints \(a,2a\) of the zero residue. Thus the number of these points is at most \(|R(E')|+1\). Applying the enlarged-window Kneser rule to \(m\) copies of \(R(E')\) and paying \(E-E'\) gives
\[
K/n\le \frac{\alpha}{m}
 +\left(c-\frac{1+\alpha}{m}\right)_+
 +O_m(1/d_*+1/n)
=\max\{\alpha/m,\ c-1/m\}+O_m(1/d_*+1/n)
\le\lambda+O_m(1/d_*+1/n).
\]

Finally if \(a\ge n/(m+1)\), use the single-target endpoint-pair bound with \(k=m\) on the selected set in \([a,E]\) whenever nonempty. It applies because \(m\) selected points cannot sum to \(n\) even with repetition. This bounds \(K\) by \(\max(n/m-a,E-n/m)+O_m(1)\le\lambda n+O_m(1)\). The count at the crossing cap is proved.

The uniform semigroup-to-distinct transfer and complement identity now give (1): the gap to the original distinct-subset optimum is uniformly \(o(n)\), and the complementary cap shifts every limit by \(1/2-c\). Since \(d_*\ge\operatorname{snd}(n)\), the upper matches the universal lower along every deeply divisible sequence, and hence gives the full liminf over \(n\). No Lean verification is claimed.
