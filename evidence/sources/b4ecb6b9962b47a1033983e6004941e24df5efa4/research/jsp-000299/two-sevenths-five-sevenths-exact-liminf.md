# JSP-000299: exact lower limits at c=2/7 and c=5/7

For \(f_c(n)=F(n,\lfloor cn\rfloor)\), the prescribed distinct-subset-sum extremum, we prove
\[
\boxed{\liminf_n f_{2/7}(n)/n=3/56,\qquad
       \liminf_n f_{5/7}(n)/n=15/56.}
\tag{1}
\]
In each case this is a limit along **every** sequence with \(\operatorname{snd}(n)\to\infty\). These extend the exact liminf part of [Matijasevick Problem 9.3](https://arxiv.org/html/2611.17205v1#S9) to two more non-reciprocal caps; the full spectra and the all-\(c\) question remain open.

Our semigroup upper will in fact have the form
\[
|S\cap[1,E]|\le 3n/56+O(n/\operatorname{snd}(n)+1),\qquad
E=\lfloor2n/7\rfloor,
\tag{2}
\]
for every even \(n\) and numerical semigroup \(S\) of Frobenius \(n\). The implied constant is absolute. This builds on the two-fifths exact liminf method, with different layer certificates and a new endpoint/Lev argument for large multiplicity. No Lean is claimed.

### 1. Lower construction and preliminary notation

The integer interval \(I=(n/8,n/7)\) generates a semigroup omitting \(n\): up to seven \(I\)-terms sum below \(n\), at least eight above. Appending all integers above \(n\) gives a numerical semigroup of Frobenius \(n\). Its disjoint bands \(I\) and \(2I\) both lie below \(E\) and contribute \(3n/56+O(1)\). This is a lower bound for every \(n\), also for distinct sums.

Let \(a\) be the multiplicity of \(S\), \(\alpha=a/n\), \(d_*=\min\{d:d\mid a,\ d\nmid n\}\), \(A=S\cap[1,E]\), and \(K=|A|\). Let \(w_j\) be the Apéry minima modulo \(a\), \(R(b)=\{j:w_j\le b\}\), and \(x_j=|R(E-ja)|/a\). We reuse the two exact rules of the two-fifths note:
* If \(2/[7(L+1)]\le\alpha\le 2/(7L)\) and \(\alpha\) is bounded away from zero, then \(K\le a\sum_{j=0}^{L-1}x_j+O(1)\). This is the exact layer sum \(\sum_{j\ge0}|R(E-ja)|-1\), discarding only layers whose thresholds are at most \(a\), and hence contain at most one residue.
* For a nonnegative tuple \({\bf u}=(u_0,\ldots,u_{L-1})\) of integer coefficients and total \(T=\sum_j u_j\ge2\), the inequality \(\sum u_j(2/7-j\alpha)\le1+\alpha\) implies
\[
{\bf u}\cdot{\bf x}\le1+(T-2)/d_*+T/a
\tag{3}
\]
by Kneser. To handle equality lower each threshold by 1, losing at most one residue per appearance. The witnesses of a target-residue sum would then total less than \(n+a\), hence at most \(n\) in their common residue \(n\bmod a\), so adding copies of \(a\) would represent \(n\). The stabilizer omits the target coset and has index at least \(d_*\). This is exactly the enlarged-window proof given there.

For \(\alpha\le5/147\), the continuous Apéry bound with \(\ell=7\) gives \(K/n\le 2/49+(3/8)\alpha+O(1/d_*+1/n)\le3/56+O(1/d_*+1/n)\).

### 2. Discrete layer certificates for \(5/147\le\alpha\le1/8\)

A tuple of length (number of terms) \(T\) and index sum \(J=\sum j u_j\) applies whenever \(\alpha\ge((2/7)T-1)/(1+J)\). In the statements below “average” means average of the indicated valid tuples, then take the specified weights. The coefficient of each \(x_j\) after combining is exactly 1. Call the total of the weights \(B\); then \(K/n\le\alpha B+O(1/d_*+1/n)\), and we verify every right endpoint times \(B\) is at most \(3/56\).

For a band with \(L\) layers, the *base four* is two copies each of \(j,L-1-j\), uniformly over \(j=0,\ldots,L-1\). It has index sum \(2(L-1)\) and mean coefficient \(4/L\) for every layer. If we append “a uniform pair of sum \(s\) from indices \([u,v]\)” below, this means take \(i\) uniform on \([u,v]\), and append \(i,s-i\), where \(s=u+v\); it adds mean coefficient \(2/(v-u+1)\) on that interval.

* \(L=8,\ \alpha\in[5/147,1/28]\): use six mirror terms, three copies each of \(j,7-j\), average with total weight \(8/6=4/3\). Its threshold \(5/154\) is below \(5/147\), and \(B=4/3\) suffices.
* \(L=7,\ \alpha\in[1/28,2/49]\): append to the base four a uniform pair of sum 7 from \([1,6]\). Its six terms have index sum 19 and threshold \(1/28\). Its coefficients are \(4/7\) at index 0 and \(19/21\) elsewhere. Weight it by \(21/19\), and add weight \(7/57\) of the triple of index 0. Thus \(B=70/57\), sufficient at \(2/49\).
* \(L=6,\ \alpha\in[2/49,1/21]\): append either the uniform pair of sum 7 from \([2,5]\), or a single uniform index from \([0,1]\). The two types have thresholds at most \(5/126\), \(3/77\) respectively. The first has coefficients \(2/3\) on the two early indices and \(7/6\) on the four late ones; the second reverses those. Give each weight \(6/11\), so \(B=12/11\).
* \(L=5,\ \alpha\in[1/21,2/35]\): append either the uniform pair of sum 6 from \([2,4]\), or a single uniform index from \([0,1]\). Both types are valid from \(1/21\). Their coefficients on the early two / late three are \((4/5,22/15)\), \((13/10,4/5)\). Give weights \(15/38,10/19\), producing \(B=35/38\).
* \(L=4,\ \alpha\in[2/35,5/77]\): use the explicit combination
\[
(0,0,6,0)\,10/63+(0,4,0,1)/7+(2,1,0,2)\,3/7+(3,0,1,0)/21.
\]
The thresholds are \(5/91,3/56,3/56,1/21\), all at most \(2/35\); \(B=7/9\).
* \(L=4,\ \alpha\in[5/77,1/14]\): append to the base four either a uniform pair of sum 4 from \([1,3]\), or the single index 0. Their thresholds are \(5/77,3/49\). Coefficients on index 0 / the three others are \((1,5/3)\) and \((2,1)\); weights \(3/7,2/7\) give \(B=5/7\).
* \(L=3,\ \alpha\in[1/14,5/56]\): the certificates are \((0,1,6)/6+(0,5,0)/10+(3,1,0)/3\). All thresholds equal \(1/14\); \(B=3/5\).
* \(L=3,\ \alpha\in[5/56,2/21]\): append either the pair of indices 1 and 2, or index 0, to the base four. Thresholds are \(5/56,3/35\); coefficients on index 0 / the other two are \((4/3,7/3)\), \((7/3,4/3)\). Weight each \(3/11\), so \(B=6/11\).
* \(L=2,\ \alpha\in[2/21,33/280]\): use \(2(1,4)/11+3(3,1)/11\). The thresholds \(3/35,1/14\) are below \(2/21\); \(B=5/11\).
* \(L=2,\ \alpha\in[33/280,1/8]\): use \(2(2,3)/7+(3,1)/7\). The thresholds \(3/28,1/14\) are below \(33/280\); \(B=3/7\).

These give the entire lower interval in (2), with uniform rounding since all tuples and bands are fixed.

### 3. A one-target endpoint rule, and the band \(1/8\le a/n\le1/7\)

If \(C\) is a set with smallest \(u\), largest \(v\), and \(n\notin kC\) for some fixed \(k\ge3\) (repeated terms allowed), then
\[
|C|\le \max(n/k-u,\ v-n/k)+O(1).
\tag{4}
\]
This is immediate when its entire interval lies on one side of \(n/k\). Otherwise shift by \(u\), set \(L=v-u,T=n-ku\), and use the endpoint pair-sum rule: fixing \(k-2\) terms to the ends forbids pair sum \(T-jL\), \(0\le j\le k-2\). For \(T<L\) the first matching forces \(T/2-O(1)\) holes, giving \(|C|\le v-n/k+O(1)\) because \(u\le n/k\). For \(L\le T\le(k-1)L\) two sums separated by \(L\) partition the two matching supports and give \(|C|\le L/2+O(1)\), at most the maximum in (4). For \(T>(k-1)L\) the last matching forces \((kL-T)/2-O(1)\) holes, giving \(|C|\le n/k-u+O(1)\) because \(v\ge n/k\). This proves (4).

When \(1/8\le\alpha\le1/7\), there are only two nontrivial layers, \(x=x_0,y=x_1\). The second counts the first early interval up to an endpoint allowance: \(a y\le1+|A\cap[a,E-a]|\), since \(E-a<2a\), so the positive points there have distinct residues and only residue 0 is shared with the representative 0. Apply (4) with \(k=7\) to this early set if nonempty (with extrema inside \([a,E-a]\)); its count is at most \(n/7-a+O(1)\), as \(E-a-n/7\le n/7-a\). Thus \(a y\le n/7-a+O(1)\).

Also \(3x+y\le1+O(1/d_*+1/a)\) by (3), since \(4(2/7)-\alpha\le1+\alpha\) already for \(\alpha\ge1/14\). Therefore
\[
K\le a(x+y)+O(1)
\le a/3+(2/3)(n/7-a)+O(n/d_*+1)
\le3n/56+O(n/d_*+1).
\]

### 4. The larger multiplicity \(a\ge n/7\) by joint reflection and Lev

Take \(M=\max A\), \(L=M-a\), \(B=\{0\}\cup A\) (empty case trivial). The sets \(3B\setminus\{0\}\) and its \(n\)-reflection are disjoint, and each lies in \([n/7,6n/7]\): positive members are \(\ge a\), all sums of three are at most \(3M\le6n/7\), and the interval is symmetric. Thus
\[
|3B|\le5n/14+O(1).
\tag{5}
\]
Also \(A\) and \(2A\) meet in at most one point since \(M\le2n/7\le2a\); hence \(|2B|\ge K+|2A|-O(1)\).

Assume \(K>3n/56+C\) for a sufficiently large constant \(C\). If \(g=\gcd B\ge3\), then \(K\le L/3+1\le n/21+O(1)\), impossible. If \(g=2\), the reflection in (5) counts only even elements because \(n\) is even, giving \(|3B|\le5n/28+O(1)\). But normalize \(B/2\) and use [Lev's increment theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=4) to obtain
\[
|3B|\ge |2B|+\min(M/2,3K-2)
\ge 3K+n/14-O(1)>5n/28+O(1).
\]
So \(g=1\) and the unscaled increment is \(|3B|\ge |2B|+\min(M,3K-2)\).

If \(|2A|\ge3K-3\), then \(|2B|\ge4K-O(1)\) and \(M\ge a+K-1\). The latter gives \(\min(M,3K-2)\ge9n/56-O(1)\), so \(|3B|\ge3n/8-O(1)>5n/14+O(1)\), contradiction. Thus \(|2A|\le3K-4\). Freiman's inverse theorem puts \(A\) in a progression of length at most \(|2A|-K+1\). A difference \(\ge3\) again contradicts the interval capacity. An even progression of difference 2 was excluded by the \(\gcd B\) case; if the progression is odd of difference 2, then \(2A\) and \(n-2A\) occupy disjoint **even** subsets of \([2n/7,5n/7]\), giving \(|2A|\le3n/28+O(1)\). This implies \(K\le3n/56+O(1)\), contradiction.

The only remaining progression step is 1, giving \(|2A|\ge K+L\). The translated set \(C=A-a\) has gcd 1: a nontrivial gcd would put \(A\) into a single congruence class of step at least 3 or into one parity, already excluded. We have
\[
2K+L+\min(M,3K-2)\le5n/14+O(1).
\]
If the minimum is \(M\), then using \(M=a+L\), \(L\ge K-1\), \(a\ge n/7\) already gives \(4K\le3n/14+O(1)\). Hence it is \(3K-2\) (a tie obeys the first bound too), giving
\[
5K+L\le5n/14+O(1),\qquad
L\le5n/56+O(1),\quad K\le5n/84+O(1).
\tag{6}
\]
Now \(\lfloor(L-1)/(K-2)\rfloor=1\) for large \(n\), since \(K>3n/56+C\), \(K-1\le L\), and \(L\le (5/3+o(1))K\). With \(H=L+1-K\), [Lev's interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) then gives
\[
[ja+2H,\ jM-2H]\subseteq jA\qquad(j\ge2).
\tag{7}
\]
If \(a\le4K-4\), these intervals overlap for all \(j\ge4\): the next lower endpoint minus the old upper endpoint is \(a-(j-4)L-4K+4\le0\). Their first lower endpoint satisfies
\[
4a+2H\le16K+2(L+1-K)\le5n/7+4K+O(1)\le20n/21+O(1)<n
\]
by (6), so the overlapping intervals eventually represent \(n\). Otherwise \(a>4K-4\ge3n/14-O(1)\); apply (4) with \(k=4\) to \(A\), obtaining
\[
K\le\max(n/4-a,M-n/4)+O(1)\le n/28+O(1)
\]
from \(M\le2n/7\), another contradiction. This finishes (2) in the last multiplicity range.

Finally use the uniform semigroup-to-distinct transfer and reflection. Along every \(\operatorname{snd}(n)\to\infty\) the \(o(n)\) transfer and (2) match the universal lower construction to first order. Such sequences exist, e.g. successive least common multiples. This proves the first result of (1); the complementary cap adds \(5/7-1/2=3/14\), giving \(15/56\).
