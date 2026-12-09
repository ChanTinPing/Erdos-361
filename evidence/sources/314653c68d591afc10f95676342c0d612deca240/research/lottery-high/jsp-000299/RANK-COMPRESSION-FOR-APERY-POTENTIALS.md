# JSP-000299 / Erdős #361: exact prime-period Apéry profile and restriction of composite periods

This addresses the middle-cap cyclic model, not the full even-target problem. In the fixed Apéry reduction, one considers a numerical semigroup of Frobenius \(n\) containing \(m\), \(r=n\bmod m\ne0\). With \(0\le c=M/n\le1\), the normalized count up to \(M\) is within \(O(m/n)\) of
\[
 \Phi_{m,r}(c)=\max_a\frac1m\sum_{i\in\mathbb Z/m}(c-a_i)_+,\quad
 a_0=0,\ a_r=1,\ 0\le a_i\le1,\ a_{i+j}\le a_i+a_j.
\]
In particular it represents the constrained semigroup problem whenever \(m=o(n)\). The overall original distinct-sum problem is asymptotically equivalent to the *unconstrained* numerical semigroup problem by the previous Roth-core reduction.

## 1. Prefix inequality for a subadditive sequence

Let \(B_1,\ldots,B_M\) be nonnegative reals with \(B_{i+j}\le B_i+B_j\) for positive \(i,j\) with \(i+j\le M\). For \(1\le k\le M\),
\[
 \sum_{i=1}^k B_i\ \ge\ \frac{k(k+1)}{2M}B_M. \tag{1}
\]
There is equality for a linear sequence. For the proof, fix \(k\), put \(S=\sum_{i=1}^k B_i\) and \(C=k(k+1)\), and induct on the endpoint \(t\ge k\) to show \(B_t\le 2tS/C\). For \(t=k\), summing \(B_i+B_{k-i}\ge B_k\) for \(1\le i<k\) yields \(2S\ge(k+1)B_k\), including \(k=1\). If \(t\ge2k\), for each \(1\le i\le k\) use \(B_i\ge B_t-B_{t-i}\ge B_t-2(t-i)S/C\). Summing gives \(S\ge kB_t-(2kt-C)S/C\), the desired result. If \(k<t<2k\), let \(l=t-k-1\). Use the induction inequality for \(t-i\) for \(1\le i\le l\) as before. Pair the remaining indices \(i\in[l+1,k]\) by \(i\leftrightarrow t-i\), obtaining twice their sum at least \((k-l)B_t\). Hence
\[
 \left(1+\frac{2lt-l(l+1)}{C}\right)S\ \ge\ \frac{k+l}{2}B_t.
\]
The coefficient on the left equals \((k+l)t/C\), from \(t=k+l+1\), proving the same bound. This argument does not assume \(B_0=0\) or any ordering of \(B\).

## 2. Exact prime-period profile

If \(m=p\) is prime and \(r\ne0\), then
\[
 \boxed{\displaystyle \Phi_{p,r}(c)=\max_{0\le k\le p-1}
 \frac{(k+1)c-k(k+1)/(2(p-1))}{p}.}\tag{2}
\]
To prove it, sort the \(p\) values into \(b_0\le\cdots\le b_{p-1}\). The endpoints are zero and one. For \(i+j\le p-1\), the sublevel sets at \(b_i,b_j\) have at least \(i+1,j+1\) points. Their sum is contained in the sublevel set at \(b_i+b_j\), and Cauchy–Davenport gives at least \(i+j+1\) points. Thus \(b_{i+j}\le b_i+b_j\). The positive-piece objective equals the maximum of \((k+1)c-\sum_{i=1}^k b_i\) over prefix lengths \(k+1\). Apply (1) with \(M=p-1\). Finally choose \(u\) so that \((p-1)u=r\), and assign \(a_{ju}=j/(p-1)\) for \(0\le j\le p-1\). This is subadditive because addition of indices modulo \(p\) only decreases an unwrapped sum. It realizes equality with every prefix inequality simultaneously.

In the case \(\operatorname{snd}(n)=4,\ c=2/5\), all permissible primes are at least five. The values for \(p=5,7,11,13\) are \(11/100,1/10,1/11,7/78\) respectively. For \(p\ge17\), (3) below gives less than \(1/10\). Consequently no prime period beats \(1/10\) when \(5\mid n\), and the precise \(11/100\) at prime period five is the best prime-period construction when \(5\nmid n\).

## 3. A bound for all moduli using the first forbidden quotient index

Let \(s=\min\{d:d\mid m,\ d\nmid n\}\); it exists since \(m\nmid n\), and put \(h=m/s\). More generally, the argument below works with any integer \(h\ge1\) bounding the order of the stabilizer for **every** sum of two potential sublevel sets at nonnegative thresholds totaling less than one. Then
\[
 \boxed{\displaystyle
 \Phi_{m,r}(c)\le \frac{hc}{m}
   +\frac1m\max_{0\le k\le m-h}\left(kc-\frac{k(k+1)}{2(m-h)}\right)
 \le\frac{c^2}{2}+\left(c-\frac{c^2}{2}\right)\frac{h}{m}. }\tag{3}
\]
Here \(h<m\), as holds for \(m/s\); in the structural application one can assume that too. Using \(h=m/s\) gives the result uniformly over all admissible potentials.

For the stabilizer claim, two such sublevel sets contain zero; their sum contains zero and misses \(r\) since \(a_r=1\). Its stabilizer \(J\) is itself contained in the sum and does not contain \(r\). In \(\mathbb Z/m\), a subgroup of index \(d\) is the set of multiples of \(d\), so \(d\nmid n\) and \(|J|\le m/s\). [Kneser](https://www.sfu.ca/~mdevos/notes/comb_numb/notes6.pdf) gives at least \(|A|+|B|-|J|\) elements in the sum. For sorted values \(b_i\), sorting therefore yields \(b_{i+j-(h-1)}\le b_i+b_j\) whenever the indicated index lies in \([0,m-1]\). For \(b_i+b_j\ge1\) it is immediate without the sumset argument. Write \(B_j=b_{j+h-1}\) for \(0\le j\le m-h\); it satisfies the subadditivity of (1) and \(B_{m-h}=1\). The first \(h\) sorted terms contribute at most \(hc\). For the remaining terms apply (1) to any contributing prefix. The second inequality in (3) follows by dropping the positive \(k/(2(m-h))\) from the subtracted term and maximizing the resulting quadratic over real \(k\).

At \(c=2/5\), the right side is \(2/25+8/(25s)\) for \(h=m/s\); \(s\ge11\) gives at most \(6/55<11/100\) and \(s\ge16\) gives at most \(1/10\). If \(\operatorname{snd}(n)=4\), \(s\) itself must be a prime power (otherwise all of its proper prime-power factors would divide \(n\)), so a composite period competing with \(11/100\) needs one of the quotients \(s=4,5,7,8,9\). More intrinsically, for \(m\ge11\), any specific potential with objective \(>6/55\) must have a pair of sublevel sets at thresholds totaling less than one whose sum is periodic with stabilizer of index at most 10: otherwise apply (3) with \(h=\lfloor m/11\rfloor\). This conclusion uses the single tested potential throughout the proof of (3).

**Remaining gap.** The small-index periodic sumsets do not by themselves imply that the original potential descends to those quotients (or that its relevant values are constant on cosets). Their target order also matters: at index four the actual target has order two, while the rank-only compression cannot distinguish that order. Finally a numerical semigroup whose least period is a positive fraction of \(n\) is not controlled by the \(O(m/n)\) equivalence to \(\Phi\). No full asymptotic value at \(q=4,c=2/5\) is claimed.
