# JSP-000299: fixed-class nonconvergence and full limit sets near every reciprocal

Set \(f_c(n)=F(n,\lfloor cn\rfloor)\). This note extracts first-order consequences of the all-target reciprocal neighborhoods, which is a finite exact theorem on its lower side. They give explicit answers to previously unresolved instances of [Matijasevick v1, Problems 9.1 and 9.3](https://arxiv.org/html/2611.17205v1#S9). They do not settle those questions at every \(c\).

## 1. Nonconvergence with the least non-divisor fixed

Let \(q\ge3\) be a prime power with \(p=q+1\) prime (e.g. \(q=4,16,256,65536\)). Then \(q\) is a power of \(2\). For every fixed real \(c>1/(q-1)\) sufficiently close to \(1/(q-1)\), there are **exactly two** limits of \(f_c(n)/n\) along \(\operatorname{snd}(n)=q\), and in fact
\[
\begin{aligned}
\lim_{\operatorname{snd}(n)=q,\ p\mid n} f_c(n)/n&=c/q,\\
\lim_{\operatorname{snd}(n)=q,\ p\nmid n} f_c(n)/n&=(2c-1/q)/(q+1).
\end{aligned}
\tag{1}
\]
The difference is \(((q-1)c-1)/(q(q+1))>0\). This is nonconvergence **within** one fixed least-nondivisor class, not just separation between odd and even targets. It already occurs in the smallest unresolved class \(q=4\) in Problem 9.1, in a one-sided interval above \(c=1/3\).

Indeed in the exact theorem with parameter \(q\), the high construction has rate \(1/(q(q-1))\) above the seam. Since \(q\) is composite, the modular value has rate \(c/q\) and dominates it. If \(p\nmid n\), the higher mixed rate follows directly from (2) in that theorem: the tail has leading size \((c-1/q)n/(q+1)\) and the multiples contribute \(cn/(q+1)\). This dominates both preceding rates, proving (1). Both divisibility conditions occur infinitely often: \(L=\operatorname{lcm}(1,\ldots,q-1)\) has exactly one factor of \(2\) fewer than \(q\), and \(p\nmid L\); take \(n=L u\) with \(u\) odd and choose \(p\mid u\) or \(p\nmid u\).

For \(q=4,c=2/3\), the particular value highlighted in Problem 9.1, the limit is instead \(1/4\): the low cap \(c=1/3\) has rate \(1/12\) for every sufficiently large target of this class by the exact seam, and reflection adds \(2/3-1/2=1/6\). The reflection here is first-order and follows from the uniform semigroup reduction and complement identity; no exact integer reflection is assumed. The same reflection transfers the nonconvergent pair (1) to the mirror interval below \(1-1/(q-1)\), adding \(c'-1/2\) at the reflected cap \(c'=1-c\).

## 2. Full spectrum and liminf near every reciprocal

Fix an integer \(m\ge2\), put \(Q=m+1\), and restrict \(c\) to a sufficiently small fixed neighborhood of \(1/m\). Then the set of all subsequential limits of \(f_c(n)/n\) over **all** positive integers \(n\) is precisely the union
\[
\begin{split}
\mathcal{L}_m(c)={}&
\{c/q:2\le q\le m,\ q\text{ a prime power}\}\\
&{}\cup\{\min(c,1/m)-1/Q\}\\
&{}\cup\{M_Q(c):Q\text{ a prime power}\}\\
&{}\cup\{(2c-1/Q)/(Q+1):Q+1\text{ prime}\},
\end{split}
\tag{2}
\]
where the last two singleton terms are simply omitted if their condition fails, and
\[
M_Q(c)=\frac{c+\mathbf 1_{\{Q\text{ prime}\}}(c-1/m)_+}{Q}.
\tag{3}
\]
In particular
\[
\liminf_{n\to\infty} f_c(n)/n=\min(c,1/m)-1/(m+1).
\tag{4}
\]
The set for the reflected caps near \(1-1/m\) is obtained by adding \(c'-1/2\) to every listed value, with \(c=1-c'\), and (4) gets the same translation.

**Why these are precisely the values.** Shrink the \(c\)-interval so \(0<c<1/(m-1)\), in addition to the reciprocal seam neighborhood. For \(\operatorname{snd}(n)=q\le m\), the strict low linear theorem yields \(c/q\). There are finitely many such labels \(q\), and all of their classes are infinite. Otherwise \(n\) is divisible by every integer through \(m\), so the reciprocal exact theorem applies uniformly, including along sequences with unbounded least non-divisor.

Its high value has rate \(H_m(c)=\min(c,1/m)-1/Q\): below the seam the displacement \(s\) is linear but the initial block parameter is \(O(\sqrt n)\), while above it the high value remains constant apart from \(O(1)\). The modular value is available only for \(Q\nmid n\), which forces \(\operatorname{snd}(n)=Q\); below the seam it is \(c/Q\) to leading order, while above it a prime \(Q\) additionally has a same-residue tail of rate \((c-1/m)/Q\). This is (3). The mixed construction is available only when \(Q+1\) is prime and does not divide \(n\), and has rate \((2c-1/Q)/(Q+1)\).

The high candidate is never larger than either applicable modular candidate or mixed candidate: below the seam the respective rate differences are \((1-mc)/Q\) and \((1-mc)/(Q+1)\); above the seam the other rates increase from the same seam value. Thus taking the exact maximum for each \(n\) gives a limit which must be one of the listed values. Conversely \(H_m(c)\) is attained when \(n\) is divisible by all integers through \(Q+1\). The value \(M_Q(c)\), if applicable, is attained along \(\operatorname{snd}(n)=Q\), imposing \((Q+1)\mid n\) as well if \(Q+1\) is prime (this coprime extra condition does not change the least non-divisor). The mixed limit, if applicable, is attained along \(\operatorname{snd}(n)=Q+1\): then \(Q\mid n\) so the modular candidate is absent. Finally \(H_m(c)\le c/Q<c/q\) for all \(q\le m\) in the neighborhood, giving (4). This proves exact full-spectrum finiteness on actual intervals, not just at the reciprocal points.

For instance sufficiently close to \(1/3\), apart from equality, there are exactly five distinct limits:
\[
\left\{\frac c2,\frac c3,\frac c4,\frac{2c-1/4}{5},\min(c,1/3)-1/4\right\}.
\]
At \(c=1/3\) the last three coincide, so there are three; \(c=2/3\) has the corresponding translated three values \(1/3,5/18,1/4\). Sufficiently close to \(1/2\), apart from equality, there are exactly three limits, compared with the two known at \(1/2\).
