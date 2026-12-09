# The three-layer range at the third quarter-band crossing

This proves one multiplicity branch of the candidate liminf upper bound at \(c_*=67/220\) for JSP-000299 / Erdős #361. It uses the normalization of the previously completed second crossing. Write \(S\) for a numerical semigroup of Frobenius number \(n\), \(q=\operatorname{snd}(n)\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor c_*n\rfloor\), \(K=|S\cap[1,E]|\). Scale positions and counts by \(n(3/55)\); let
\[
 N=55/3,\qquad C=67/12,\qquad \beta=a/(3n/55).
\]
Then
\[
 K\le3n/55+O(n/q+1)\qquad\text{if }C/4\le\beta\le C/3 . \tag{1}
\]
This is just the three-layer range. The other multiplicities and the complete liminf at \(c_*\) are not claimed here. No Lean verification is claimed.

Let \(x_i=|R_a(E-ia)|/a\), where \(R_a\) is the Apéry sublevel modulo \(a\). The scaled count is \(\beta(x_0+x_1+x_2)+O(1/n)\). A row \(\mathbf u\) is admissible when \(\beta\ge(C\sum u_i-N)/(1+\sum i u_i)\); the enlarged-window Kneser bound then gives \(\mathbf u\cdot\mathbf x\le1+O(1/q+1/n)\). The table covers the first part:

| Range | Weighted rows | Largest required \(\beta\) | Sum of weights |
|---|---|---|---|
| \([67/48,14/9]\) | \([3(2,2,0)+4(2,0,3)+2(0,4,1)]/14\) | \(115/84\) | \(9/14\) |
| \([14/9,8/5]\) | \([3(2,2,0)+2(1,1,4)]/8\) | \(91/60\) | \(5/8\) |

Each combination has coefficient 1 on all three variables and the weight sum times the right endpoint is 1. On the rest assume the desired bound fails by more than a sufficiently large constant times \(n/q+1\). Since \((2,2,0)\) is admissible, the earliest physical set \(P=S\cap[a,E-2a]\) has scaled size \(w>1-\beta/2\), including any fixed absolute \(O(1/n)\) margin needed below. Its span \(L_P\) is at most \(C-3\beta\), and its minimum is \(a\). We may assume \(6\mid n\): otherwise \(q\le3\) and the error absorbs the whole count.

## 1. The gap deals with \(\beta\ge56/33\)

The adjustable-modulus argument excludes \(S\) from \([D,4]\), \(D=(N-4\beta)/3\), in scaled units. Indeed a modulus \(b\) in that interval has the truncated cap \(\min(E,\lfloor(n+b-1)/4\rfloor)<a+b\), and four-copy Kneser bounds the original scaled count by \(\max((b/(3n/55))/4,C-N/4)+O(1/q+1/n)\le1+O(1/q+1/n)\). Here \(C-N/4=1\). If \(\beta\ge11/6=N/10\), then \(2\beta\in[D,4]\), an immediate contradiction.

For \(\beta\in[56/33,11/6]\), every \(p\in P\), in scaled units, has \(p+\beta\le C-\beta<4\) and \(p+\beta\notin[D,4]\). Doubling also cannot hit that gap. Consequently \(P\subset[\beta,D/2]\cup[2,D-\beta]\). If the high interval has no points of \(P\), the ten-term endpoint bound gives \(w\le N/10-\beta+O(1/n)\), since that is the larger endpoint distance from the center \(N/10\). Thus \(\beta/2+w\le1+O(1/n)\) already from \(\beta=5/3\).

If the high interval has points, let their minimum and maximum be \(h,H\). Low points must miss \([D-h,4-h]\cup[D-H,4-H]\), which overlap since \(H-h\le D-\beta-2\le4-D\) for \(\beta\ge56/33\). Adding the surviving low ranges and the high span gives
\[
 w\le (D-H-\beta)+(D/2+h-4)_++(H-h)+O(1/n)
   \le D-\beta-2+O(1/n).
\]
Here \(D-H-\beta\ge0\) since \(H+\beta\le D\); for the final bound use \(h\ge2,\ D\le4\). Thus \(\beta/2+w\le1+O(1/n)\) for \(\beta\ge56/33\). In either case \((2,2,0)\) bounds the aggregate as desired.

## 2. A sharp ten-versus-eleven obstruction

In \(8/5\le\beta\le56/33\), let \(g=\gcd(P-a)\). Since \(C-3\beta<4(1-\beta/2)\), \(g\le3\) for large \(n\). On normalizing \(P\) by subtracting \(a\) and dividing by \(g\), Lev's [exact interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) has parameter \(\kappa\le3\) for \(g=1\), or \(\kappa\le1\) for \(g=2,3\). Its interval for \(kP\) runs from \(k\beta+B\) to \(k(\beta+L_P)-B\), in congruence \(ka\bmod g\), where
\[
 B=\kappa\big(2L_P-g(\kappa+1)w\big)+O(1/n).
\]
Use \(L_P\ge gw-O(1/n)\). The following cases put \(N\) in a sumset, impossible:
* \(g=2\): for \(k=10\) the left endpoint is at most \(6\beta+2C-4+O(1/n)<N\) and right at least \(10\beta+20w-O(1/n)>N\). The target and the progression are even.
* \(g=3\): for \(k=9\) the left endpoint is at most \(6\beta+2C-6+O(1/n)<N\) and the right at least \(9\beta+27w-O(1/n)>N\); both are in residue 0 modulo 3.
* \(g=1,\ \kappa=2\) or \(3\): use \(k=10\). The left endpoint is at most \(4C-6+\beta+O(1/n)\) or \(6C-12-2\beta+O(1/n)\), respectively, each \(<N\) on the entire band. The right endpoint is at least \(10\beta+12w-O(1/n)\) or \(10\beta+16w-O(1/n)\), respectively, each \(>N\).

Only \(g=1,\ \kappa=1\) remains. The ten-fold left endpoint is at most \(5\beta+2C-2+O(1/n)<N\), while the eleven-fold right is at least \(11\beta+11w-O(1/n)>N\). Since \(n\notin S\), the other two endpoints must obey
\[
 10\beta+8L_P+2w\le N+O(1/n),\qquad
 11\beta+2L_P-2w\ge N-O(1/n).
\]
The first and \(L_P\ge w-O(1/n)\) yield \(10\beta+10w\le N+O(1/n)\), while eliminating \(L_P\) between the two yields \(10w\le34\beta-3N+O(1/n)\). With \(w>1-\beta/2\) the first forces \(\beta\le(N-10)/5=5/3\), and the second \(\beta\ge(10+3N)/39=5/3\), even before using the strict margin. Retaining its \(O(1/n)\) cushion makes the two bounds incompatible. This concludes (1).
