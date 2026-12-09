# JSP-000299: exact lower limits at c=2/9 and c=7/9

For \(f_c(n)=F(n,\lfloor cn\rfloor)\) in the original distinct-sum problem,
\[
\boxed{\liminf_n f_{2/9}(n)/n=1/30,\qquad
       \liminf_n f_{7/9}(n)/n=14/45 .}
\tag{1}
\]
These are also limits along every sequence for which \(\operatorname{snd}(n)\to\infty\). These are new instances of the liminf part of [Matijasevick Problem 9.3](https://arxiv.org/html/2611.17205v1#S9); the general \(c\) problem and the full spectra stay open.

For even \(n\) we prove the semigroup upper \(K\le n/30+O(n/\operatorname{snd}(n)+1)\), uniformly over numerical semigroups \(S\) of Frobenius \(n\), where \(K=|S\cap[1,E]|\), \(E=\lfloor2n/9\rfloor\). The universally valid lower bound comes from the open integer interval \(I=(n/6,n/5)\), which has \(n/30-O(1)\) points below \(E\) and whose positive sums avoid \(n\) even allowing repetitions: at most five terms are below \(n\), at least six are above. As usual append every integer above \(n\) to make a numerical semigroup. A second construction attaining the same leading rate is the two bands from \((n/10,n/9)\). No Lean verification is claimed.

## 1. Rules for the Apéry layers

Write \(a\) for the multiplicity, \(\alpha=a/n\), \(d_*=\min\{d:d\mid a,\ d\nmid n\}\), \(w_j\) for the Apéry minima modulo \(a\), and \(x_i=|\{j:w_j\le E-i a\}|/a\). Then \(d_*\ge\operatorname{snd}(n)\). Follow the first two-fifths proof: each member of \(S\) in a residue is a minimum plus a nonnegative multiple of \(a\), so all layer counts sum exactly to \(K+1\). When \(2/[9(L+1)]\le\alpha\le2/(9L)\), only the first \(L\) layers can contribute more than one residue. Away from \(\alpha=0\), this gives \(K\le a\sum_{i<L}x_i+O(1)\). For any tuple of \(T\ge2\) layers with index sum \(J\), the inequality
\[
\alpha\ge \frac{(2/9)T-1}{1+J}
\tag{2}
\]
makes their total threshold at most \(n+a\). By lowering each threshold by one (losing at most one residue in that layer), the selected Apéry witnesses sum below \(n+a\). A combined residue equal to \(n\bmod a\) would then allow padding by copies of \(a\) to reach \(n\), impossible. Kneser on the cyclic residue group gives sum of the tuple's \(x_i\)'s at most \(1+O(1/d_*+1/a)\) for any of the fixed tuples below: the stabilizer has index \(\ge d_*\), since it is contained in the sumset, and the target coset is missing. More precisely the errors are \((T-2)/d_*+T/a\), as proved in the linked note.

If \(\alpha\le28/1215\), the continuous Apéry averaging at \(\ell=9\) gives \(K/n\le 2/81+3\alpha/8+O(1/d_*+1/n)\le1/30+O(1/d_*+1/n)\). We now cover all higher \(\alpha\).

## 2. Rational certificates for \(\alpha\in[28/1215,1/10]\)

For each band below, a positive weighted combination of tuple inequalities has left side \(\sum_{i<L}x_i\). If the sum of the weights is \(B\), this proves \(K/n\le\alpha B+O(1/d_*+1/n)\). Each displayed right end times \(B\) is \(\le1/30\).

The *base six* for \(L\) layers is three copies each of \(j,L-1-j\), averaged uniformly on \(j=0,\ldots,L-1\). Its index sum is \(3(L-1)\) and its mean coefficient on each layer is \(6/L\). Appending a uniform index from some fixed set adds its uniform marginal weight on that set. A supplement \(t x_i\) means the tuple consisting of \(t\) copies of layer \(i\), verified by (2).

* **\(L=9\), \([28/1215,2/81]\):** append a uniform index from all nine layers to the base six, valid from \(1/45\). Weight the average by \(9/7\); \(B=9/7\).
* **\(L=8\), \([2/81,1/36]\):** append a uniform index from \([1,7]\) to the base six, valid from \(5/207\). The mean coefficients are \(3/4\) at 0 and \(25/28\) elsewhere. Weight by \(28/25\) and add weight \(1/25\) on \(4x_0\); \(B=29/25\).
* **\(L=7\), \([1/36,2/63]\):** append a uniform index from \([1,6]\) to the base six, valid from \(1/36\). Coefficients \(6/7\) at 0 and \(43/42\) elsewhere. Weight by \(42/43\), and add \(7/172\) on \(4x_0\); \(B=175/172\).
* **\(L=6\), \([2/63,1/27]\):** append a uniform index from \([2,5]\), valid from \(5/162\). Its coefficients early 0,1 / late 2–5 are \(1,5/4\). Weight \(4/5\), then add \(1/20\) each on \(4x_0,4x_1\); \(B=9/10\).
* **\(L=5\), \([1/27,2/45]\):** append a uniform index from \([2,4]\), valid from \(1/27\). Coefficients early / late are \(6/5,23/15\). Weight \(15/23\), add \(5/92\) on \(4x_0\) and \(1/23\) on \(5x_1\); \(B=3/4\).
* **\(L=4\), \([2/45,5/99]\):** append just index 3, valid from \(5/117\), with coefficients \(3/2,3/2,3/2,5/2\). Weight \(2/5\), then add respectively \(1/10,2/25,1/15\) on \(4x_0,5x_1,6x_2\); \(B=97/150\).
* **\(L=4\), \([5/99,1/18]\):** append a uniform index from \([1,3]\), valid from \(5/99\), with coefficients \(3/2\) at 0 and \(11/6\) elsewhere. Weight \(6/11\), and add \(1/22\) on \(4x_0\); \(B=13/22\).
* **\(L=3\), \([1/18,5/72]\):** use \(7(0,1,8)/76+5(2,3,1)/19+9(4,1,0)/76\). All thresholds equal \(1/18\); \(B=9/19\).
* **\(L=3\), \([5/72,2/27]\):** append one of \(\{1,2\}\) uniformly to the base six, valid from \(5/72\), coefficients \(2,5/2,5/2\). Weight \(2/5\), then add \(1/20\) on \(4x_0\); \(B=9/20\).
* **\(L=2\), \([2/27,7/75]\):** use \(3(0,7)/28+(4,1)/4\). Thresholds \(5/72,1/18\); \(B=5/14\).
* **\(L=2\), \([7/75,1/10]\):** use \((2,5)/6+(4,1)/6\). Thresholds \(5/54,1/18\); \(B=1/3\).

The supplement thresholds for \(4x_0,4x_1\) are nonpositive, \(5x_1\) is valid from \(1/54\), and \(6x_2\) from \(1/39\); all are within their uses. For each row the tuple lengths, number of layers, and weights are bounded absolute constants, so the errors in (2) are uniform.

## 3. Early two-layer and single-layer bands

For \(\alpha\in[1/10,1/9]\), use \(x=x_0,y=x_1\). The early physical points \(P=S\cap[a,E-a]\) occupy distinct first-occurrence residues because \(E-a<2a\), so \(ay\le1+|P|\), allowing for the zero residue. The single-target endpoint rule in the two-sevenths proof, applied with \(k=9\), bounds \(|P|\) by \(n/9-a+O(1)\): the maximum of the two distances from \(n/9\) to the endpoints of the host \([a,E-a]\) is at most \(n/9-a\). The rule is proved by fixing \(k-2\) terms to the two extrema and charging missing pairs at an end, or in two complementary supports. It uses only \(n\notin9P\), true precisely because \(S\) omits \(n\). Using \(4x+y\le1+O(1/d_*+1/a)\), valid from \(\alpha\ge1/18\), gives
\[
K/n\le \alpha/4+(3/4)(1/9-\alpha)+O(1/d_*+1/n)
\le1/30+O(1/d_*+1/n).
\]

For \(\alpha\in[1/9,2/15]\) only \(x=x_0\) can give more than one residue, and \(4x\le1+O(1/d_*+1/a)\) by (2). Thus \(K/n\le\alpha/4+O(1/d_*+1/n)\le1/30+O(1/d_*+1/n)\).

## 4. Large multiplicity \(a\ge2n/15\)

Put \(A=S\cap[1,E]\), \(M=\max A\), \(L=M-a\), \(B=\{0\}\cup A\), and suppose \(K=|A|>n/30+C\) for a sufficiently large absolute constant \(C\). The set \(4B\setminus\{0\}\) and its reflection \(n-(4B\setminus\{0\})\) are disjoint; their union lies in \([n/9,8n/9]\), since \(a\ge2n/15\), \(4M\le8n/9\). Hence
\[
|4B|\le7n/18+O(1).
\tag{3}
\]

If \(A\) were in one parity class, both \(2A\) and \(4A\) would be even. They are disjoint because \(2M\le4n/9<4a\), and their union is disjoint from its \(n\)-reflection, also even since \(n\) is even. Again all points of these four sets lie in \([n/9,8n/9]\), so
\[
|2A|+|4A|\le7n/36+O(1),\qquad
6K-O(1)\le |2A|+|4A|.
\]
This conflicts with \(K>n/30+C\), since \(7/216<1/30\). Any congruence class of step at least 3 holds at most \((M-a)/3+1\le4n/135+1<n/30\) here. In particular \(A-a\), and also \(B\), have gcd 1.

The three sets \(A,2A,3A\) are contained in \(3B\); the only possible overlap is \(2A\cap3A\) in \([3a,2M]\). Set \(J=(2M-3a)_+\), so this costs at most \(J+1\) points. Apply [Lev's repeated-sum increment](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=4) to \(A-a\) (second to third sum) and \(B\) (third to fourth sum). It gives
\[
|4B|\ \ge\ K+2|2A|+\min(L,3K-5)-J+\min(M,4K-3)-O(1).
\tag{4}
\]
In fact \(L\le4n/45<3K-O(1)\), so the first minimum is \(L\); and \(\min(M,4K-3)\ge 2n/15-O(1)\).

If \(|2A|\ge3K-3\), then (4) gives at least \(11n/30+L-J-O(1)\). If \(J=0\), then \(L\ge K-1\) gives a bound \(2n/5-O(1)\), contradicting (3). If \(J>0\), \(L-J=2a-M\ge2n/45\), an even stronger contradiction. Thus \(|2A|\le3K-4\), and Freiman \(3K-4\) puts \(A\) in an arithmetic progression of length \(|2A|-K+1\) or less. Its step is 1 by the excluded congruence classes, giving \(|2A|\ge K+L\).

Now (4) gives \(3K+3L-J+\min(M,4K-3)\le7n/18+O(1)\). If \(J>0\), \(3L-J=M\ge3a/2\ge n/5\), so the left side is at least \(n/10+n/5+2n/15-O(1)>7n/18+O(1)\). Hence \(J=0\). If the last minimum is \(M\), substitute \(M=a+L\), \(L\ge K-1\) to get \(7K+a\le7n/18+O(1)\). But \(M\le4K-3\) implies \(a\le3K+O(1)\), hence \(7K+a\ge(10/3)a-O(1)\ge4n/9-O(1)>7n/18+O(1)\), contradiction. Therefore
\[
7K+3L\le7n/18+O(1),\quad K\le7n/180+O(1),\quad L\le7n/135+O(1).
\tag{5}
\]
The last estimate follows by using \(K\ge n/30\). In particular \(\lfloor(L-1)/(K-2)\rfloor=1\), because \(K-1\le L<2K\) with fixed linear room at the upper side.

Let \(H=L+1-K\). [Lev's exact-interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) in the normalized set \(A-a\) now gives \([ja+2H,jM-2H]\subseteq jA\) for \(j\ge2\). If \(a\le L+4K-4\), these intervals overlap for all \(j\ge5\): next left minus previous right is \(a-(j-4)L-4K+4\le0\). Their first left endpoint obeys
\[
5a+2H\le7L+18K+O(1)\le35n/36+O(1)<n
\]
by (5), so \(n\) is represented, impossible. Otherwise \(a>L+4K-4\ge5K-O(1)\ge n/6-O(1)\). Use the single-target endpoint rule with \(k=5\) on \(A\) to get
\[
K\le\max(n/5-a,M-n/5)+O(1)\le n/30+O(1),
\]
the promised contradiction. This proves the upper for all large multiplicities, and finishes the uniform semigroup bound.

Finally the distinct-to-semigroup transfer and complement identity apply: the transfer loses \(o(n)\) uniformly, so along every \(\operatorname{snd}(n)\to\infty\) the upper bound matches the universal lower. Such sequences exist (successive least common multiples). This proves the first exact liminf, and the complementary cap adds \(7/9-1/2=5/18\), giving \(14/45\).
