# A two-layer certificate from \(1/7\) to \(1/6\)

This short appendix supplies the last nonuniform Apéry case in the small-real-cap problem (JSP-000299, Erdős #361, Matijasevick Problem 9.3). It treats exactly \(1/7\le c\le1/6\), with multiplicity ratio \(c/3\le a/n\le c/2\). The other multiplicities are covered by the general balanced-layer and single-layer arguments, with no need for a separate local Lev estimate.

Let \(S\) be a numerical semigroup of Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor cn\rfloor\), \(K=|S\cap[1,E]|\), and \(d_*\) the least divisor of \(a\) not dividing \(n\). Such a divisor exists because \(a\nmid n\). Put
\[
 \alpha=a/n,\quad t=\max\{1/56,c-1/7\},\quad
 \beta=\alpha/t,\quad
 x=|R(E)|/a,\quad y=|R(E-a)|/a ,
\]
where \(R(z)\) consists of residues whose nonnegative Apéry minima are at most \(z\). The exact layer count gives \(K/n\le \alpha(x+y)+O(1/n)\). Indeed only levels \(0,1\) can contain more than residue \(0\), since \(E-2a\le a\) and all nonzero Apéry minima exceed \(a\). All error bounds below are absolute \(O(1/d_*+1/n)\) for \(K/n\) and likewise for normalized row inequalities in this band, where \(a\ge n/21\).

## Two-layer rows

If nonnegative integers \(u,v\) satisfy \(T=u+v\ge2\) and \(Tc\le 1+(v+1)\alpha\), then
\[
 u x+v y\le1+O(1/d_*+1/a). \tag{1}
\]
For completeness, reduce each of the two integer thresholds by one (at most one residue lost per layer, and both still contain \(0\) for large \(n\)). A sum of \(T\) minima from these thresholds is strictly less than \(n+a\). If its residue were \(n\bmod a\), its value would therefore be at most \(n\), and adding copies of \(a\) would give \(n\in S\). Kneser's inequality for the \(T\)-fold sum of the resulting residue sets gives (1): if its stabilizer has index \(d\), then \(0\) is in the sum while \(n\bmod a\) is not, so \(d\mid a\), \(d\nmid n\), and the omitted coset has size \(a/d\). Consequently the sum of the component cardinalities is at most \(a+(T-2)a/d\).

For every \(T\ge7\),
\[
 (Tc-1)/t\le 9T-56. \tag{2}
\]
The ratio increases up to \(c_*=9/56\) while \(t=1/56\), and on the upper interval it is \(T+(T/7-1)/(c-1/7)\), which is nonincreasing. Thus a row \((u,v)\) in (1) is valid whenever \(\beta\ge(9T-56)/(v+1)\). The initial \(T=7\) rows \((3,4),(4,3)\) are valid even without (2), since \(\alpha\ge c/3\) and \((7-4/3)c\le17/18<1\).

The following list gives a weighted sum of rows with coefficient \(1\) on both \(x,y\). Its rightmost column is the sum of weights (before error), so multiplication by \(\beta\) proves \(\alpha(x+y)\le t+O(1/d_*+1/n)\) throughout the listed range.

| Range of \(\beta\) | Weighted rows \((u,v)\) | Resulting bound on \(x+y\) |
|---|---|---|
| \(\beta\le7/2\) | \((3,4)/7+(4,3)/7\) | \(2/7\) |
| \(7/2\le\beta\le4\) | \((4,4)/4\) | \(1/4\) |
| \(4\le\beta\le21/5\) | \(2(3,6)/21+(5,3)/7\) | \(5/21\) |
| \(21/5\le\beta\le13/3\) | \(2(4,5)/13+(5,3)/13\) | \(3/13\) |

In order, the new rows in the last three lines require \(\beta\ge16/5\), \(\beta\ge\max(25/7,16/4)\), and \(\beta\ge\max(25/6,16/4)\). Both the applicability and the normalization follow literally from these ratios.

## Final part of the band

Let \(P=S\cap[a,E-a]\). The elementary repeated-sum endpoint bound proved in Section 3 here says
\[
 |P|\le\max\{n/k-\min P,\max P-n/k\}+O(1)
\]
when \(P\) is nonempty and \(n\notin kP\), where repetitions are allowed and \(k\ge2\) is fixed. If \(P\) is empty here, \(y=1/a\) and the estimate below still holds with an added \(O(1/n)\), since \(\alpha\le c/2\le\max(1/12,c-1/12)\). With \(k=12\), semigroup closure and \(ay\le |P|+1\) give
\[
 \alpha y\le b(c)-\alpha+O(1/n),\qquad b(c)=\max\{1/12,c-1/12\}. \tag{3}
\]
The function \(b\) is nondecreasing and \(1\)-Lipschitz; at \(c_*=9/56\), it equals \(1/12=(14/3)t(c_*)\). Since \(t\) is constant below \(c_*\) and increases at slope \(1\) above, \(b(c)\le(14/3)t(c)\) throughout. Also (1) with \((6,1)\) is valid for \(\beta\ge13/3\), since its threshold from (2) is \(7/2\). Combining,
\[
 \begin{aligned}
 K/n &\le \alpha(x+y)+O(1/n) \\
     &\le \alpha/6+(5/6)(b(c)-\alpha)+O(1/d_*+1/n)\\
     &\le \left(\frac{35}{9}-\frac{26}{9}\right)t+O(1/d_*+1/n)=t+O(1/d_*+1/n).
 \end{aligned}
\]
This finishes \(L=2\), with no divisibility requirement beyond keeping the explicit \(d_*\)-error. In particular the entire estimate is uniform in \(1/7\le c\le1/6\), and the error goes to zero on every sequence with \(\operatorname{snd}(n)\to\infty\). This appendix is not a claim about the general cap spectrum outside the range supported by the full layered proof.
