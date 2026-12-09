# JSP-000299: uniform discrete Apéry certificates at c=2/5

Let \(S\) be a numerical semigroup of Frobenius number \(n\), multiplicity \(a\), \(E=\lfloor2n/5\rfloor\), and \(\alpha=a/n\). Use \(d_*=\min\{d:d\mid a,\ d\nmid n\}\) from the Apéry note. The following bound is uniform:
\[
\alpha\in[1/20,\,17/150]
\quad\Longrightarrow\quad
|S\cap[1,E]|\le \frac n{10}\left(1+\frac3{d_*}\right)+O(1).
\tag{1}
\]
In particular it is a \(n/10+o(n)\) upper bound in this multiplicity band when \(\operatorname{snd}(n)\to\infty\), with \(n/10-O(1)\) a lower bound on the unrestricted optimum by the two packets. The lower endpoint \(1/20\) is below the \(4/75-o(1)\) lower bound on a near-extremizer, so it leaves no small-multiplicity gap. The two-packet construction itself has a different multiplicity, around \(n/6\); (1) does **not** claim attainability at each multiplicity in its covered band.

Write \(V_j=|R(E/n-j\alpha)|/a\), with \(R\) the Apéry residue set. In each row below the first \(m\) layer arguments are eventually nonnegative, and any omitted layer with nonnegative argument has argument at most \(\alpha\), so contains only the residue of zero: \(a\) itself has the same residue. Hence the sum of all progression counts, with zero removed, gives
\[
|S\cap[1,E]|=a\sum_{j=0}^{m-1} V_j+O(1).
\tag{2}
\]
This is direct exact counting by layers, not continuous integration followed by a potentially linear rounding term. The constants are uniform since \(\alpha\ge1/20\) and there are at most nine nonnegative layer arguments.

For any tuple \(J=(j_1,\ldots,j_k)\) from the table, its height sum is at most \(2k/5-\alpha\sum_{\nu=1}^k j_\nu\). The right side is at most 1 already at the left endpoint of its row, as follows from the listed indices. The Kneser inequality in the linked note therefore gives \(\sum_\nu V_{j_\nu}\le 1+(k-2)/d_*\le1+3/d_*\). In each row every index \(0,\ldots,m-1\) occurs exactly \(r\) times across its \(N\) tuples, counting repetitions, so summing gives \(\sum_{j<m}V_j\le (N/r)(1+3/d_*)\).

One intervening row uses a slightly stronger target exclusion observed by the middle seat. In any fixed target residue modulo \(a\), a sum strictly below \(n+a\) is at most \(n\). Thus the Apéry Kneser argument with target missing remains valid for strictly sub-\((1+\alpha)\) total height. If integer height bounds sum to exactly \(n+a\), lower one positive bound by 1: this removes at most one residue from its set (one possible Apéry representative of that exact integer), and costs only \(O(1/a)\) in the resulting inequality. For \(\alpha\in[9/100,1/10]\), use the first four layers and the tuple \((0,1,2,3)\). Its height sum is at most \(8/5-6\alpha<1+\alpha\) throughout this interval, including both endpoints, so \(\sum_{j=0}^3V_j\le1+2/d_*\). The fifth and subsequent arguments are at most \(\alpha\), as used in (2), and multiplying by \(\alpha\le1/10\) proves the desired bound here as well.

Use \(\mathcal P_m\) for the \(m\) tuples \((j,j,m-1-j,m-1-j)\), \(0\le j<m\). A prefactor such as \(2(0,0,2)\) means two copies of the tuple, not that its indices are doubled.

| Multiplicity ratio \(\alpha\) | \(m\) | Tuples | \(N/r\) |
|---|---:|---|---:|
| \([1/20,2/35]\) | 7 | \(\mathcal P_7\) | \(7/4\) |
| \([2/35,3/50]\) | 6 | \((0,3,4,4),(1,2,3,5),(0,1,5,5),(0,1,4),(2,2,3)\) | \(5/3\) |
| \([3/50,1/15]\) | 6 | \(\mathcal P_6\) | \(3/2\) |
| \([1/15,3/40]\) | 5 | \(2(0,2,3,4),(1,1,3,4),(0,1,2)\) | \(4/3\) |
| \([3/40,2/25]\) | 5 | \(\mathcal P_5\) | \(5/4\) |
| \([2/25,3/35]\) | 4 | \((0,2,3,3),(1,1,3,3),(1,2,2,3),(0,0,3),3(0,1,2)\) | \(7/6\) |
| \([3/35,9/100]\) | 4 | \(4(0,1,3,3),(0,2,2,3),(1,2,2,2),4(0,1,2)\) | \(10/9\) |
| \([1/10,1/9]\) | 3 | \(3(0,0,2),3(0,1,1),(0,2,2,2),2(1,1,2,2)\) | \(9/10\) |
| \([1/9,17/150]\) | 3 | \(3(1,2,2,2,2),5(0,0,2),7(0,1,1)\) | \(15/17\) |

The right endpoint of each row multiplied by \(N/r\) is exactly \(1/10\). Combining with (2) proves (1). The proof is a finite collection of tuple inequalities valid uniformly for the entire real intervals, not finite checks of particular \(n\). The region above the covered band is handled separately in the middle seat's combined proof. This is a semigroup upper bound; its use for the original distinct-terms problem is only through the uniform leading-order transfer, no new Lean.
