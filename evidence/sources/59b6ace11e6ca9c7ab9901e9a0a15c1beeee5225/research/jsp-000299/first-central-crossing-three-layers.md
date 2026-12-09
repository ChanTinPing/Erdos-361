# Three Apéry layers at \(c=23/60\)

At \(c=23/60\) and with the notation of the one-/two-layer proof, write \(N=12,C=23/5,\beta=12a/n\) for lengths in units \(n/12\). The result here is
\[
 |S\cap[1,\lfloor cn\rfloor]|\le n/12+O(n/\operatorname{snd}(n)+1)
 \quad\text{if } C/4\le\beta\le C/3. \tag{1}
\]
Here \(S\) is any numerical semigroup of Frobenius number \(n\), with minimum positive point \(a\). This is the three-layer branch only; smaller multiplicities are separate. No Lean verification is claimed.

Use ordinary normalized Apéry layers \((x,y,z)=(V(C),V(C-\beta),V(C-2\beta))\) and count \(\beta(x+y+z)+O(1/n)\) in scaled units. As before, an integer row \(u\) is admissible from \((C\sum u_i-N)/(1+\sum i u_i)\), and arbitrary nonnegative threshold tuples of total at most \(N+\beta\) also give a Kneser bound of \(1+O(1/\operatorname{snd}(n)+1/n)\) after decreasing integer thresholds by one as needed. In the rest of the proof such errors are implicit. In the two initial ranges the coefficients below total 1 on each variable and the weight sum times the right endpoint is 1:

| Range | Weighted rows | Largest required \(\beta\) | Weight sum |
|---|---|---|---|
| \([23/20,11/9]\) | \([3(2,1,0)+5(1,1,2)+(0,3,1)]/11\) | \(16/15\) | \(9/11\) |
| \([11/9,19/15]\) | \([9(2,1,0)+(1,0,4)+5(0,2,3)]/19\) | \(11/9\) | \(15/19\) |

For \(19/15\le\beta\le32/25\), put \(d=32/5-5\beta\ge0\) and \(y'=V(C-\beta-d),z'=V(C-2\beta-d)\). The rows \(3y+y'\) and \(2x+z+z'\) have total threshold \(N+\beta\). Weight them \(1/4,1/2\) and add \(1/4\) of \(y-y'\) and \(1/2\) of \(z-z'\), each at most \(d/\beta+O(1/n)\). This gives the bound \((3/4)(\beta+d)=24/5-3\beta\le1\). For \(32/25\le\beta\le4/3\), the rows \(4y\) and \(2x+2z\) give \(x+y+z\le3/4\) directly.

## 1. An arbitrary modulus that leaves at most two layers

Suppose (1) fails by more than a sufficiently large absolute constant times the allowed error. The rows \(2x+y\) and \(4y\) give \(x+y\le5/8\). Hence the earliest physical set \(P=S\cap[a,E-2a]\) has scaled size \(w>1-5\beta/8\), with a fixed absolute \(O(1/n)\) excess margin if desired, because \(\beta z\le w+O(1/n)\).

There is no selected point \(b\) of \(S\) whose scaled position \(\gamma\) satisfies
\[
 (C-\beta)/2\le\gamma\le9/5. \tag{2}
\]
Indeed choose this \(b\) as the Apéry modulus instead of \(a\). All positive points of \(S\) are still at least \(a\), and \(C-2\gamma\le\beta\); so below the virtual third layer there are at most two constant-size exceptional witnesses \(0,a\), and all further layers contribute only \(O(1)\) points in total. Thus use exactly the low-\(\gamma\) two-layer score inequalities from the one-/two-layer proof: with the arbitrary modulus \(b\), the target-residue threshold is \(N+\gamma\) and the stabilizer index is still at least \(\operatorname{snd}(n)\), since witnesses can be padded by copies of \(b\in S\). Specifically for \(\gamma\le8/5\) the rows \(2x'+y',4y'\) give count at most \(5\gamma/8\le1\); they apply from \(\gamma\ge32/25\), which holds because \(\beta\le C/3\). For \(8/5\le\gamma\le9/5\), the extra threshold \(s=N+\gamma-2C\) gives \(\gamma x'\le3/5\) using \(2x'+V_b(s)\) plus the physical slope bound; \(x'+3y'\le1\) then gives count at most \(2/5+\gamma/3\le1\). All errors are uniform in \(b\). This contradicts failure of (1) and proves (2).

It follows that \(P\) lies in two possible intervals, up to \(O(1)\) integer boundary positions:
\[
 P_{\rm lo}\subset[\beta,(C-\beta)/2],
 \qquad P_{\rm hi}\subset[9/5,C-2\beta]. \tag{3}
\]
In fact endpoints exactly inside the gap are absent; the weak intervals are harmless. The second interval is unoccupied for \(\beta\ge7/5\).

If \(P_{\rm hi}\) is empty, the span \(L\) of \(P\) satisfies \(L\le(C-3\beta)/2<2(1-5\beta/8)<2w\) with room. Thus its difference gcd is 1 and normalized Lev parameter is 1 (or \(P\) is a full interval). For \(\beta\le52/35\), its eight-fold interval runs between \(8\beta+2L-2w+O(1/n)\) and \(8(\beta+L)-2L+2w+O(1/n)\). The first is at most \(C-2+(25/4)\beta+O(1/n)<12\), while the second is at least \(8\beta+8w-O(1/n)>8+3\beta\ge12\), retaining the strict failure margin near \(4/3\). Thus \(n\in8P\). For \(\beta\ge52/35\), add the physical low width to the \(x+y\) estimate: \(5\beta/8+(C-3\beta)/2\le1\). Either way the low-only case is closed.

## 2. When both early intervals contribute

If the high interval is occupied, \(4/3\le\beta\le7/5\). Let \(v,u\) be the scaled sizes of \(P_{\rm hi}\) and \(P_{\rm lo}\), respectively. The high set omits the shifted target \(n-2a\) from its five-fold sum (otherwise add two copies of \(a\)). The one-target endpoint bound gives
\[
 v\le (3-2\beta)/5+O(1/n),\qquad
 u>2/5-9\beta/40 .
\]
Indeed the scaled center is \((12-2\beta)/5\), and its farther endpoint in (3) is the lower one \(9/5\) for \(\beta\ge4/3\). The lower bound on \(u\) follows from \(w=u+v>1-5\beta/8\), retaining the same fixed endpoint margin by enlarging the failure constant. The low set contains \(a\) and has span \(L\le(C-3\beta)/2\). Since \(L\le3(2/5-9\beta/40)\) here, its difference gcd \(g\le2\); after normalization by subtracting \(a\) and dividing by \(g\), its Lev parameter is at most 2 for \(g=1\), at most 1 for \(g=2\). Its \(k\)-fold interval begins at \(k\beta+B\) and ends at \(k(\beta+L)-B\) in class \(ka\bmod g\), with \(B=\kappa(2L-g(\kappa+1)u)+O(1/n)\); also \(L\ge gu-O(1/n)\).

Choose a high point at scaled position \(b\in[9/5,C-2\beta]\). If \(g=1,\kappa=2\), seven low points plus \(b\) reach \(N\): the left endpoint is at most \((7/20)\beta+3C-12/5+O(1/n)<12\), using the physical low span and lower bound on \(u\); the right is at least \(7\beta+12u+b-O(1/n)>(43/10)\beta+33/5-O(1/n)>12\). If \(g=1,\kappa=1\), the interval of seven low terms plus \(b\) still begins below 12, while that of six low terms plus two copies of \(b\) ends above 12, by the same inequalities with \(B=2L-2u+O(1/n)\). Explicitly the first left is at most \((49/20)\beta+2C-4/5+O(1/n)<12\), and the second right is at least \(6\beta+6u+2b-O(1/n)>(93/20)\beta+6-O(1/n)>12\). To miss 12 in both then forces
\[
 7\beta+5L+2u+b\le12+O(1/n),\qquad
 6\beta+2L-2u+2b\ge12-O(1/n).
\]
Eliminating \(L\) gives \(7u\le8\beta+4b-18+O(1/n)\le4C-18+O(1/n)=2/5+O(1/n)\), contrary to \(u>2/5-9\beta/40\).

If \(g=2\), choose \(b\) to be the minimum high point, so \(b\le C-2\beta-v+O(1/n)\). In \(6P_{\rm lo}+2b\) the integer residue is always even, and we may assume \(n\) even since otherwise \(\operatorname{snd}(n)=2\). The left endpoint is at most
\[
 6\beta+2L-4u+2b+O(1/n)
 \le3C-4+\tfrac32\beta+2v+O(1/n)
 \le11+\tfrac7{10}\beta+O(1/n)<12,
\]
using \(u+v=w>1-5\beta/8\) and the upper bound on \(v\). The right is at least \(6\beta+12u+2b-O(1/n)>(33/10)\beta+42/5-O(1/n)>12\). Thus \(n\) is in this even progression for large \(n\), the final contradiction. This closes the entire three-layer range.
