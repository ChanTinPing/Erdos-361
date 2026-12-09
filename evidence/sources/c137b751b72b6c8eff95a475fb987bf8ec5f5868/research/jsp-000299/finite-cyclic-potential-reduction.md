# JSP-000299 — a cyclic optimization for any sublinear period

This is a short structural attempt on the unresolved fixed-ratio problem, especially \(q=\mathrm{snd}(n)=4\), \(1/3<c<1/2\). It does not determine the unrestricted \(q=4\) limit. The input is the semigroup approximation and reflection; the subadditive cone itself is the standard Apéry/Kunz group cone, compare [Kaplan–O'Neill](https://doi.org/10.5070/C61055385). The point here is to match the exact truncated objective with a uniform \(O(m)\) rounding error in both directions.

Let \(G_m(n,M)\) be the maximum of \(|S\cap[1,M]|\) over numerical semigroups \(S\) of Frobenius number \(n\) that contain \(m\), not necessarily as their least positive member. Let \(m\ge2\), \(r=n\bmod m\ne0\), and \(c=M/n\in[0,1]\). For \(a:\mathbb Z/m\mathbb Z\to[0,1]\) impose
\[
 a_0=0,\qquad a_r=1,\qquad a_{i+j}\le a_i+a_j\quad(i,j\in\mathbb Z/m\mathbb Z),
\]
and put \(\Phi_{m,r}(c)=\max_a m^{-1}\sum_i(c-a_i)_+\). Then, with uniform constants,
\[
 n\Phi_{m,r}(c)-2m-1\le G_m(n,M)\le n\Phi_{m,r}(c)+m.
\tag{1}
\]
The maximization can be written as finitely many linear programs, by replacing \(\sum_i(c-a_i)_+\) by \(\max_J\sum_{i\in J}(c-a_i)\). In particular (1) is asymptotically exact for \(m=o(n)\), with no assumption that \(m\) stays fixed or divides a prescribed modulus.

**Upper.** For a feasible semigroup let \(w_i\) be its minimum in residue \(i\). The points of \(S\) in that residue are exactly \(w_i+jm\), \(j\ge0\). Since every integer above \(n\) lies in \(S\) and \(n\) does not, \(w_r=n+m\) and \(w_i\le n+m\) for all \(i\). Additivity gives \(w_{i+j}\le w_i+w_j\), so \(a_i=w_i/(n+m)\) is feasible in the potential problem. Counting up to \(M\) in the residue gives at most \((M-w_i)_+/m+1\le n(c-a_i)_+/m+1\). Sum this over the residues.

**Lower.** Given a feasible potential, set \(w_0=0,\ w_r=n+m\). For any other \(i\ne0\), choose \(w_i\) to be the smallest integer congruent to \(i\) and at least \(n a_i+m\). Thus for every \(i\ne0\), \(na_i+m\le w_i<na_i+2m\). For nonzero \(i,j\) with nonzero \(i+j\), the two \(m\)-buffers give \(w_i+w_j\ge n(a_i+a_j)+2m\ge w_{i+j}\); inequalities involving zero are immediate. Consequently the progressions \(w_i+m\mathbb Z_{\ge0}\) form an additive set containing \(m\) and omitting \(n\). Adjoin all integers larger than \(n\) to produce Frobenius number \(n\). The shift \(w_i-na_i<2m\) loses fewer than two expected positive-part counts each, and excluding zero costs one. This gives (1).

**Small \(q=4\) test, \(c=2/5\).** Along \(n\equiv6\pmod{12}\), the modulus \(m=4\), \(r=2\), forces \(a_1,a_3\ge1/2\), so \(\Phi_{4,2}(2/5)=1/10\). If \(5\nmid n\), relabel \(\mathbb Z/5\) multiplicatively to make \(r=1\). Then \(3\cdot2,\ 2\cdot3,\ 4\cdot4\) are all 1 in this group, giving \(a_2\ge1/3,\ a_3\ge1/2,\ a_4\ge1/4\); also \(a_2+a_4\ge1\). At most one of the nonzero residues can contribute, and the maximum is \((2c-1/4)/5=11/100\), attained by putting \(a_{4j}=j/4\) for \(j=0,1,2,3,4\). This is a special case of the higher-prime band lower construction, not itself a priority claim. In contrast, if \(5\mid n\), there is no permissible semigroup containing 5. Neither fact determines the unrestricted maximum, or proves different limits: other moduli remain available.

For comparison, with \(c=2/5\), even an arbitrary distinct-sum avoiding set whose minimum lies at or above \(n/4\) has size at most \(n/10+O(1)\). Indeed if \(|A|>n/10+O(1)\), some selected \(b\) lies in \([3n/10,2n/5]\), since the part below \(3n/10\) has only \(n/20+O(1)\) integers. The interval \(I=[n/4,2n/5]\) intersects \(n-b-I\) in length at least \(n/10\), providing at least \(n/20-O(1)\) disjoint complementary pairs. Exclude the midpoint and any pair using \(b\); the others each have at most one selected endpoint, else a distinct triple hits \(n\). Since \(I\) itself has roughly \(3n/20\) integers, the assertion follows. The main unbridged case is not covered by this estimate: multiplicities between \(o(n)\) and \(n/4\) need a different geometric argument, and the cyclic optimization still needs uniform control as \(m\to\infty\). The known general envelope at \(q=4,c=2/5\) is \(7/60\), leaving a genuine gap from the \(11/100\) subsequence lower bound.
