# Upper three-layer band at the second central crossing \(59/140\)

Let \(S\) be a numerical semigroup of Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(q=\operatorname{snd}(n)\), \(E=\lfloor(59/140)n\rfloor\). Measure positions and counts in units \(n/10\), writing \(\beta=10a/n,\ N=10,\ C=59/14\). This note proves
\[
 |S\cap[1,E]|\le n/10+O(n/q+1)\qquad(62/49\le\beta\le C/3).
\]
No other multiplicities, fixed least-nondivisor classes, or Lean verification are claimed by this note.

Write \(x,y,z\) for the normalized Apéry sublevel cardinalities at \(C,C-\beta,C-2\beta\), and \(P=S\cap[a,E-2a]\) with scaled size \(w\) and span \(L\). As in the prior crossing, apply enlarged-window Kneser with threshold total at most \(N+\gamma\) for any positive selected modulus \(\gamma\); integer cutoff rounding costs only \(O(1/n)\). All normalized row errors are \(O(1/q+1/n)\). A virtual threshold at \(s=N+\beta-2C\) gives
\[
 2x+y\le1+(37/14-2\beta)_+/\beta+O(1/q+1/n).
\]
Also \(x+2y\) is admissible, so when \(\beta\le37/28\), \(\beta(x+y)\le37/42+O(1/q+1/n)\). 

## 1. The variable modulus and the low early interval

A failure of the sharp bound forces \(S\cap[D,3]=\emptyset\) in scaled units, where \(D=135/28-3\beta/2\). Here and below use this claim only when \(D\le3\). Indeed a selected positive modulus \(b\) in this range allows the truncated cap \(E_b=\min(C,(N+b)/3)\), reducing the integer cap by \(O(1)\) if needed to ensure a strict sum window. Three copies of the retained Apéry residues give at most \(b/3\) in scaled counts. The repeated-residue points beyond their first appearances can only occur above \(\beta+b\); charge their full physical width, then the number of points lost in truncation. The resulting bound is
\[
 b/3+(E_b-\beta-b)_++C-E_b
 \le\max(b/3,\ C-N/3,\ C-\beta-2b/3)+O(1/q+1/n)\le1+O(1/q+1/n).
\]
The inequality also holds for the floor conventions; all ranges have fixed positive scale. This proves absence of the interval. In particular for \(\beta\ge17/14\), the physical early points \(p\in P\) have \(p+\beta\le C-\beta\le3\) and cannot meet the gap. Also \(2p\) cannot meet it. Thus \(P\subset[\beta,D/2]\cup[3/2,C-2\beta]\).

For every \(\beta\ge62/49\), the high interval has no selected points. If it had one, of scaled value \(b\), use \(b\) as a two-layer modulus, since \(\beta+2b\ge C\). The row \(2x_0+x_1\) would give total \(\le b/2+F(C-b)/2+O(1/q+1/n)\), where \(F(t)\) now denotes the scaled physical number of positive \(S\)-points up to \(t\). Four copies of the usual modulus-\(a\) sublevel at \(t=C-b\) are admissible since \(4(C-b)\le N+\beta\); hence \(F(t)\le\beta/4+F(t-\beta)+O(1/q+1/n)\). As \(t\ge2\beta\), adding physical width above \(\beta\) gives total at most \(C/2-7\beta/8+O(1/q+1/n)\le1+O(1/q+1/n)\), a contradiction.

For the range \(\beta\le37/28\), the row \(3y+z\) is admissible from its threshold \((4C-N)/(1+3+2)=8/7<62/49\). Combining it with \(3/5\) of the virtual \(2x+y\) row and \(1/5\) of \(3y+z\) gives \((6/5)(x+y+z)-z\) on the left. Failure therefore implies
\[
 w>(2/5)\beta-27/70, \tag{1}
\]
retaining any fixed \(O(1/n)\) slack if necessary. The low-only span \(L\le D/2-\beta =135/56-(7/4)\beta\) is strictly below \(2w\) for \(\beta\ge62/49\), so the difference gcd and Lev parameter of \(P\) are both 1. For \(\beta\ge127/98\), its seven-fold interval already hits \(N\): its left endpoint is \(7\beta+2L-2w+O(1/n)<10\), and its right endpoint is at least \(7\beta+7w-O(1/n)>10\) by (1) with the strict margin.

For \(\beta\ge37/28\), we still have \(2x+y\le1+O(1/q+1/n)\), \(3y+z\le1+O(1/q+1/n)\). Then the same combination gives \(w>6/5-4\beta/5\). This is enough up to \(\beta\le C/3\): the low-only width is \(D/2-\beta\), and \(D/2-\beta\le 6/5-4\beta/5\) for \(\beta\ge37/28\). This contradicts failure. No application of the seven-fold rule at these larger \(\beta\) is needed.

## 2. Three bands and two dense centered intervals

We are left with \(62/49\le\beta\le127/98\), \(w>(2/5)\beta-27/70\). Set \(h=\beta+L\) and \(\Delta_P=L-w\). The seven-fold left is below \(N\), so the right must obey \(7\beta+5L+2w\le10+O(1/n)\). The exact limiting region of \((\beta,w,L)\) has four vertices
\[
 (62/49,8/49,8/49),\ (62/49,59/490,59/490),\
 (62/49,59/490,221/1225),\ (127/98,13/98,13/98),
\]
from the inequalities on \(\beta,w,L\), \(L\ge w\), and the seven-fold right endpoint. The additional low-only span bound does not remove any of these vertices.

For a further scaled point \(b\in S\), \(jP+kb\) forbids \(b\) throughout
\[
 I(j,k)=\big[(10-jh+2\Delta_P)/k,\ (10-j\beta-2\Delta_P)/k\big]
\]
up to integer endpoints. With \(j\ge3\) this is [Lev's exact interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2); all folds used in the following interval chains have \(j\ge3\). The chain \(I(5,2),I(6,1),I(4,2)\) starts below \(C-2\beta\) (by at least \(29/196\)) and extends to the right endpoint \(r(4,2)\). Its forward overlap margins are at least \(37/245,4/49\), reverse margins \(39/49,192/245\). The second chain \([D,3],I(3,2),I(5,1)\) reaches right endpoint \(r(5,1)\): the middle interval starts below 3 and ends above 3, and its forward overlap with \(I(5,1)\) is at least \(3/98\), with the reverse also positive. Each figure is an affine endpoint evaluated at the four listed vertices. Therefore the remaining physical points beyond \(P\) are confined to sets \(M\subset[r(4,2),D]\) and \(H\subset[r(5,1),C]\), ignoring at most \(O(1)\) edge points.

The shifted target \(n-2a\) is absent from \(2H\). Reflection within its ambient interval bounds the scaled size \(v\) of \(H\) by \(\max(5-\beta-r(5,1),C-5+\beta)+O(1/n)=C-5+\beta+O(1/n)\). For two summands this endpoint bound is the elementary disjoint-pair matching, allowing a central equal pair only if legal (here it is forbidden too). The larger distance is the right-hand one by the vertex bounds. Let \(m\) be the scaled size of \(M\). Failure gives \(m>1-w-(C-5+\beta)\), so \(m\ge5/14-O(1/n)\). Its span \(L_M\le D-r(4,2)\), and checking the same four vertices gives
\[
 \Delta_M=L_M-m\le 0.115+O(1/n),\qquad
 2(w-\Delta_P)-\Delta_M\ge33/4900-O(1/n).
\]
The latter number is the minimum affine difference obtained by using the displayed lower bound on \(m\). In particular the difference gcd of \(M\) is one and its Lev parameter is one. Also \(\Delta_P\le3/50\).

Let \([p^-,p^+]\), \([m^-,m^+]\) be intervals centered in the actual spans of \(P,M\), with lengths their scaled cardinalities (size-minus-one can be used exactly at cost \(O(1/n)\)). The four-fold \(M\) interval contains the four centered copies, since Lev's margin \(2\Delta_M\) equals half of \(4\Delta_M\). Its right endpoint is \(>N\) (already \(\min M+m\) times 4 suffices), forcing \(m^-\ge N/4-O(1/n)\). Of course \(p^-\ge\beta-O(1/n)\).

We bound \(p^++m^+\) using three mixed sums. Seed \(P+3M\) with the Lev interval of \(3M\); its length far exceeds \(P\)'s largest gap, so all translates by \(P\) overlap and gain its full span. This gives upper endpoint at least \(p^++3m^++(\Delta_P-\Delta_M)/2-O(1/n)\). For \(5P+M\), seed with \(5P\), then add the full \(M\) span; the upper endpoint is at least \(5p^++m^++(\Delta_P+\Delta_M)/2-O(1/n)\). For \(3P+2M\), seed with the two-term \(P\) pairing interval, of length \(2(w-\Delta_P)+O(1/n)\), then add \(P,M,M\). The translates overlap because the seed length exceeds all their gaps: \(\Delta_P\le3/50\), and the preceding strict inequality bounds \(\Delta_M\). This gives upper endpoint at least \(3p^++2m^++\Delta_M-\Delta_P/2-O(1/n)\). The left endpoints in all these comparisons are \(<N\) with fixed margin: \(p^-\le h-w\le 1.36\), \(m^-\le D-m\le2.57\), and the possible extra left margins above the centered sums are \(<0.06\). Hence every such right endpoint is at most \(N+O(1/n)\), for otherwise \(n\in S\).

If \(\Delta_M\le\Delta_P\), weight \(P+3M,5P+M\) by \(2/7,1/7\); the additional right margins are both nonnegative. If \(\Delta_M>\Delta_P\), weight \(P+3M,3P+2M\) by \(1/7,2/7\); the net right margin is \((3\Delta_M-\Delta_P)/14>0\). Thus \(p^++m^+\le3N/7+O(1/n)\) in either case, and the entire scaled count obeys
\[
 w+m+v\le3N/7-\beta-N/4+C-5+\beta+O(1/n)=1+O(1/n).
\]
This bounds the remaining high three-layer band.
