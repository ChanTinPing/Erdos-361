# Four and five layers at \(c=23/60\)

At the first central crossing \(c=23/60\), write \(S\) for a numerical semigroup of Frobenius number \(n\), \(a\) for its least positive point, \(E=\lfloor23n/60\rfloor\), and \(q=\operatorname{snd}(n)\). In scaled units \(n/12\) let
\[
 N=12,\quad C=23/5,\quad \beta=12a/n.
\]
This note proves \(|S\cap[1,E]|\le n/12+O(n/q+1)\) for four or five nontrivial layers, i.e. \(C/6\le\beta\le C/4\). The larger-multiplicity three layers are separate. This is a multiplicity-scoped upper, not a fixed-class spectrum or a Lean result.

For a modulus \(\gamma=b/(n/12)\) with \(b\in S\setminus\{0\}\) (possibly \(b=a\)), let \(V_\gamma(t)\) denote the fraction of residue classes with Apéry minima up to scaled position \(t\). As in the earlier notes, a row \(\mathbf u\) on the variables \(x_j=V_\gamma(C-j\gamma)\) is admissible from
\[
 \gamma\ge (C\sum u_j-N)/(1+\sum j u_j).
\]
It bounds \(\sum u_j x_j\le1+O(1/q+1/n)\); the stabilizer index is at least \(q\), and one can floor and reduce integer thresholds by one to make the tuple sum strictly below \(n+b\). The same rule applies to virtual cutoffs with the sum of the chosen threshold values at most \(N+\gamma\); changing a threshold by length \(d\) changes its fraction by at most \(d/\gamma+O(1/n)\). In our bands all relevant moduli are bounded away from zero in scaled units. Count all layers and discard only \(O(1)\) integer points if \(\beta+L\gamma\ge C\): the later thresholds \(C-j\gamma,\ j\ge L\), are at most the least positive point \(\beta\) (within rounding). This allows a certificate on \(L\) layers for an arbitrary positive \(b\in S\), with the original minimum \(a\) still determining the tail. The physical earliest layer at threshold \(C-(L-1)\gamma\) contributes at most the count of positive \(S\)-points at or below that threshold plus \(O(1)\).

## 1. A supply of four-layer modulus exclusions

With \(L=4,\ (x,y,z,w)=(x_0,x_1,x_2,x_3)\), the following ordinary combinations give coefficient one on each variable. Each weight sum times the right endpoint is at most 1.

| Modulus range | Weighted rows | Largest required \(\gamma\) | Sum of weights |
|---|---|---|---|
| \([23/25,1]\) | \((1,1,1,1)\) | \(32/35\) | \(1\) |
| \([1,26/25]\) | \([10(2,1,0,0)+5(1,0,2,2)+6(0,2,1,2)+3(0,1,3,1)]/25\) | \(1\) | \(24/25\) |
| \([16/15,37/34]\) | \([7(2,0,1,1)+14(1,2,0,1)+9(1,1,2,0)+4(0,0,3,4)]/37\) | \(16/15\) | \(34/37\) |
| \([37/34,12/11]\) | \([2(2,0,1,1)+3(1,2,0,1)+5(1,1,2,0)+(0,1,0,7)]/12\) | \(124/115\) | \(11/12\) |
| \([12/11,59/54]\) | \([9(2,0,1,1)+18(1,2,0,1)+23(1,1,2,0)+4(0,0,1,8)]/59\) | \(49/45\) | \(54/59\) |

For \(\gamma\in[26/25,132/125]\), put \(z'=V_\gamma(N-3C+4\gamma)\). The row \(3y+z'\) is admissible, with \(z-z'\le(32/5-6\gamma)/\gamma+O(1/n)\). Add the combination
\[
 (3y+z')/13+(2x+y)/2+7(4w+2y)/52+3(2w+4z)/13+(z-z')/13 .
\]
The ordinary rows are admissible from \(26/25\), and the normalized capped count after multiplying by \(\gamma\) is at most \(25\gamma/52+32/65+O(1/q+1/n)\le1+O(1/q+1/n)\). Thus the arbitrary-modulus upper is available on \([23/25,132/125]\) and \([16/15,59/54]\) whenever at most four nontrivial layers remain. If the desired count bound is violated by a large enough fixed error constant, **no** positive \(b\in S\) can have its scaled value in these bands subject to \(\beta+4\gamma\ge C\).

## 2. Remaining four-layer bands

Take \(\gamma=\beta\), and suppose first \(132/125\le\beta\le16/15\), under failure of the target bound. The first three layers have total at most \(17/20+O(1/q+1/n)\) in residue fractions, by weighting \((2x+y),(2y+2z),5z\) respectively \(1/2,1/4,1/10\). Thus the earliest physical set \(P=S\cap[a,E-3a]\) must have scaled size \(p>1-17\beta/20\), with a fixed absolute \(O(1/n)\) excess margin at endpoints if needed.

The interval \([16/15,59/54]\) is absent from \(S\) by §1. Also \([G,4/3]\), where \(G=(C-\beta)/3\), is absent by the low-modulus three-layer certificate in the three-layer note, which uses only the Kneser rows and virtual counts for \(\gamma\in[C/4,4/3]\). Indeed \(\beta+3\gamma\ge C\) for \(\gamma\ge G\). So the only early windows in (scaled) \(P\) are \([\beta,16/15]\), \([59/54,G]\), and \([4/3,C-3\beta]\).

In fact the middle window is empty in all of \(S\). Otherwise let its smallest selected point have scaled value \(\gamma\). Use it as modulus with four layers: the first three fractions sum to at most \(9/11+O(1/q+1/n)\) by the row combination \([3(2,1,0)+5(1,1,2)+(0,3,1)]/11\), valid from \(16/15\). The fourth threshold \(C-3\gamma<4/3\) can only count points in \([\beta,16/15]\) or \([\gamma,G]\), up to rounding. Thus scaled count is at most
\[
 (9/11)\gamma+(16/15-\beta)+(G-\gamma)+O(1/q+1/n)
 = G+16/15-\beta-(2/11)\gamma+O(1/q+1/n)<1+O(1/q+1/n).
\]
For the strict margin use \(\beta\ge132/125,\gamma\ge59/54\); this makes the main term \(<0.994\). This is impossible. The upper part of \(P\) is therefore in \([4/3,C-3\beta]\). Apply the one-target endpoint rule there with eight summands and shifted target \(n-a\), forbidden because adding \(a\) would reach \(n\). Its scaled size is at most \(\max((12-\beta)/8-4/3,C-3\beta-(12-\beta)/8)+O(1/n)\le8/125+O(1/n)\); the low part has width at most \(16/15-132/125\). The total is \(<1-17\beta/20\), contradiction.

For \(\beta\ge11/10\) (up to \(C/4\)), the first three fractions sum to at most \(9/11\) as above. The earliest part fits in \([\beta,C-3\beta]\), so the ten-summand endpoint bound gives scaled size at most \(6/5-\beta+O(1/n)\) (this is the farther distance to center \(6/5\)). Then \(9\beta/11+6/5-\beta\le1\).

Finally suppose \(59/54\le\beta\le11/10\). Again \(P=S\cap[a,E-3a]\) now has scaled size \(p>1-9\beta/11\) if failure occurs, and span \(L_P\le C-4\beta\). Thus its difference gcd \(g\le2\), and after subtracting \(a\) and dividing by \(g\), Lev's parameter is at most 2 if \(g=1\), at most 1 if \(g=2\). If \(g=2\), the even ten-fold interval hits 12: its left endpoint is at most \(2C-4+(58/11)\beta+O(1/n)<12\), and its right at least \(10\beta+20p-O(1/n)>12\). Here we may assume \(n\) even since otherwise \(q=2\). If \(g=1,\kappa=2\), ten-fold left is at most \(4C-6-12\beta/11+O(1/n)<12\), right at least \(10\beta+12p-O(1/n)>12\). These formulas follow by using the [Lev interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) with margin \(\kappa(2L_P-g(\kappa+1)p)+O(1/n)\).

For the remaining \(g=1,\kappa=1\), let \(h=\beta+L_P\) and \(B=2(L_P-p)\). The ten-fold left is at most \(2C-2+(40/11)\beta+O(1/n)<12\), so its right must stay at most 12 up to \(O(1/n)\), i.e. \(10\beta+8L_P+2p\le12+O(1/n)\). For upper \(b\in S\), each mixed \(jP+kb\) forbids the scaled interval
\[
 I(j,k)=\left[(12-jh+B)/k,(12-j\beta-B)/k\right]
\]
apart from \(O(1)\) integer edge positions. Three pairs form three consecutive forbidden bands:
\[
 I(9,1)\cup I(7,2),\quad I(8,1)\cup I(5,2),\quad I(7,1)\cup I(3,2).
\]
For explicit arithmetic, the exact limiting region \(59/54\le\beta\le11/10,\ p\ge1-9\beta/11,\ L_P\ge p,\ 10\beta+8L_P+2p\le12\) has four vertices
\[
 (59/54,29/270,29/270),\ (59/54,7/66,32/297),\
 (59/54,7/66,7/66),\ (11/10,1/10,1/10).
\]
Checking the linear quantities at the vertices, \(I(9,1)\) begins at least \(1/10\) below \(C-3\beta\); successive forward overlaps within the three pairs are at least \(3/10,1/5,1/10\), reverse at least \(19/20,17/20,3/4\). Denote interval endpoints by \(\ell(j,k),r(j,k)\). The two internal possible surviving widths \(\ell(8,1)-r(7,2)\) and \(\ell(7,1)-r(5,2)\) are nonnegative, and \(C-r(3,2)>0\). Their sum plus \(C-r(3,2)\) and the early mass \(p\) is at most \(19/20\), evaluating the same affine sum at the four vertices. All boundary errors are \(O(1/n)\). This excludes the last four-layer band.

## 3. The five-layer bands

For small \(\beta\) in the five-layer range, the following ordinary rows have coefficient one on each variable and weight sum times the right endpoint at most 1.

| Range | Weighted rows | Largest required \(\beta\) | Weight sum |
|---|---|---|---|
| \([23/30,4/5]\) | \([(2,0,0,0,2)+2(1,1,0,1,1)+2(0,1,2,1,0)]/4\) | \(32/45\) | \(5/4\) |
| \([4/5,64/75]\) | \([29(1,1,1,0,1)+29(1,1,0,2,0)+6(1,0,2,1,0)+6(0,1,3,0,0)+5(0,0,1,0,7)]/64\) | \(4/5\) | \(75/64\) |
| \([64/75,13/15]\) | \([29(2,0,1,0,0)+12(0,3,0,0,1)+24(1,1,0,1,2)+9(1,0,0,4,0)+31(0,1,2,1,1)]/91\) | \(11/13\) | \(15/13\) |

Let \(13/15\le\beta\le C/5\), and assume failure. The first four fractions can be controlled by using the rows on the first four indices with weights
\[
 (2,1,0,0)/2+(0,2,1,1)/4+3(0,0,3,2)/13+3(0,0,1,5)/52 .
\]
The first row is valid without adjustment for \(\beta\ge9/10\); for smaller \(\beta\) it costs \(d/\beta\) in the normalized row limit, where \(d=9/5-2\beta\), by using \(2x_0+V_\beta(N+\beta-2C)\) as in the earlier two-layer proof. The other rows are admissible from \(13/15\). Thus the scaled count of the first four layers is at most \(27\beta/26+(9/5-2\beta)_+/2+O(1/q+1/n)\). In particular, for \(\beta\le9/10\) the earliest physical part \(P=S\cap[a,E-4a]\) has scaled size \(p>1/10-\beta/26\), retaining fixed \(O(1/n)\) slack if necessary.

The modulus gaps of §1 now exclude all positive \(S\) points in
\[
 [(C-\beta)/4,132/125],\qquad [16/15,59/54],
\]
because for such a modulus \(\gamma\) one has \(\beta+4\gamma\ge C\). This confines \(P\) to a low interval \([\beta,(C-\beta)/4]\), or two high intervals \([132/125,16/15]\), \([59/54,C-4\beta]\) (intersecting each with the true cutoff if necessary). If the high part is empty, the low width is \((C-5\beta)/4\), at most \(1/10-\beta/26\) for \(\beta\ge13/15\), so no failure is possible for \(\beta\le9/10\). If \(\beta\ge9/10\), the high part is automatically empty because \(C-4\beta\le1<132/125\); then the first-four bound plus the low width gives \(C/4-11\beta/52<1\).

Suppose now the high part is occupied, so \(\beta\le(C-132/125)/4<9/10\). Its first interval contributes at most \(16/15-132/125+O(1/n)\). The upper interval omits the shifted target \(n-a\) from its ten-fold sum, so the endpoint rule gives size at most \((12-\beta)/10-59/54+O(1/n)\) (this is the larger endpoint distance for \(\beta\ge13/15\) when the interval is occupied). Subtracting these upper bounds from \(p>1/10-\beta/26\) shows the low part has scaled size \(u>7/200\): the resulting lower bound increases in \(\beta\) and exceeds \(7/200\) already at \(13/15\). Its span \(L\) is at most \((C-5\beta)/4\le1/15<2u\); hence gcd and Lev parameter are both 1. For any high point \(b\), the mixed sum of eleven low points and two copies of \(b\) has left endpoint at most
\[
 11\beta+2L-2u+2b+O(1/n)
 \le \tfrac12\beta+\tfrac52 C-2u+O(1/n)<12 .
\]
The right endpoint is at least \(11\beta+11u+2b-O(1/n)>12\), using \(\beta\ge13/15,u>7/200,b\ge132/125\). Thus \(n\in S\), the final contradiction. All five-layer cases are closed.
