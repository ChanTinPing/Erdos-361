# The four-layer range at the third quarter-band crossing

For the \(c_*=67/220\) branch of JSP-000299 / Erdős #361, let \(S\) be a numerical semigroup of Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor c_*n\rfloor\), \(q=\operatorname{snd}(n)\). Scale positions and sizes in units of \(3n/55\), and write
\[
 N=55/3,\qquad C=67/12,\qquad \beta=a/(3n/55).
\]
The result of this note is
\[
 |S\cap[1,E]|\le3n/55+O(n/q+1)\qquad(C/5\le\beta\le C/4). \tag{1}
\]
It complements the three-layer branch. Neither the other multiplicity branches nor full spectra at fixed \(q\) are claimed by this note. No Lean verification is claimed.

Let \(V(t)\) be the fraction of the residues modulo \(a\) whose Apéry minima are at most the scaled value \(t\), interpreted equivalently using the floored integer threshold. The scaled count is \(\beta(x+y+z+w)+O(1/n)\) with
\[
 (x,y,z,w)=(V(C),V(C-\beta),V(C-2\beta),V(C-3\beta)).
\]
The cap \(E\) and the value \(C\) have the same floored integer cap; all further Apéry layers contribute \(O(1)\) integer points. For nonnegative thresholds whose sum is at most \(N+\beta\), the enlarged-window Kneser bound bounds the sum of the corresponding \(V\)'s by \(1+O(1/q+1/n)\) for any bounded number of them. Decrease each integer cutoff by one if needed, retaining residue 0 and losing at most one residue per threshold. This bound holds for **arbitrary** thresholds, not only integer translates of the cap.

## 1. Two virtual thresholds close the narrow central range

Suppose \(83/64\le\beta\le4/3\) and set
\[
 s_1=N+\beta-3C,\qquad s_2=N+2\beta-3C,\qquad
 u=V(s_1),\quad v=V(s_2),\quad d=4-3\beta.
\]
These are finite thresholds between the actual layers, with \(s_1\ge C-3\beta\), and
\[
 (C-2\beta)-s_1=(C-\beta)-s_2=d\ge0.
\]
Each length-\(d\) interval can add at most \(d(3n/55)+O(1)\) Apéry minima; thus
\[
 w-u\le0,\qquad z-u\le d/\beta+O(1/n),\qquad
 y-v\le d/\beta+O(1/n).
\]
Kneser gives \(3x+u\le1+O(1/q+1/n)\) and \(2x+y+v\le1+O(1/q+1/n)\) because both threshold sums are exactly \(N+\beta\).

For \(\beta\le13/10\), use the linear combination
\[
 \tfrac13(3y+2z)+\tfrac{2}{15}(3x+u)+\tfrac3{10}(2x+z+3w)
 +\tfrac1{30}(z-u)+\tfrac1{10}(w-u).
\]
Its left side is \(x+y+z+w\), the first and third Kneser rows being admissible from \(115/96\) and \(91/72\), respectively. The upper bound for the scaled count is
\[
 \tfrac{23}{30}\beta+d/30+O(1/q+1/n)
 =\tfrac23\beta+\tfrac2{15}+O(1/q+1/n)\le1+O(1/q+1/n).
\]
For \(\beta\ge13/10\), instead use
\[
 \tfrac5{23}(4w+3y)+\tfrac5{23}(3x+u)+\tfrac3{23}(w+6z)
 +\tfrac4{23}(2x+y+v)+\tfrac5{23}(z-u)+\tfrac4{23}(y-v).
\]
Again its left side is \(x+y+z+w\); the first and third Kneser rows are admissible from \(83/64\). This gives
\[
 \tfrac{17}{23}\beta+\tfrac9{23}d+O(1/q+1/n)
 =\tfrac{36-10\beta}{23}+O(1/q+1/n)\le1+O(1/q+1/n).
\]
Thus the genuinely fractional portion uses just two virtual Apéry thresholds and a Lipschitz counting bound, with no numerical optimizer required to check it.

## 2. The other four-layer ranges

A row \(\mathbf u\) on \(x,y,z,w\) is admissible from \(\beta\ge(C\sum u_i-N)/(1+\sum i u_i)\), indices starting at 0. The following rows have unit total coefficient on each variable and weight sum times the right endpoint at most 1.

| Range | Weighted rows | Largest required \(\beta\) | Sum of weights |
|---|---|---|---|
| \([67/60,55/48]\) | \([41(3,0,0,1)+13(1,3,0,0)+39(0,2,3,0)+19(0,1,1,5)]/136\) | \(83/76\) | \(14/17\) |
| \([5/4,75/58]\) | \([19(2,1,0,2)+19(1,2,1,1)+18(1,1,3,0)+2(0,0,1,9)]/75\) | \(5/4\) | \(58/75\) |
| \([75/58,83/64]\) | \([3(1,3,0,0)+31(2,1,0,2)+3(0,4,0,1)+13(0,1,5,0)]/65\) | \(91/72\) | \(10/13\) |
| \([4/3,26/19]\) | \([13(2,2,0,0)+(0,0,6,1)+5(0,0,4,5)]/26\) | \(4/3\) | \(19/26\) |

For \(\beta\in[55/48,5/4]\), the balanced truncated tuple with five summands and index total at least 7 gives the bound
\[
 4\beta/5+(C-(N+8\beta)/5)_++O(1/q+1/n)
 =\max(4\beta/5,C-N/5-4\beta/5)+O(1/q+1/n)\le1+O(1/q+1/n).
\]
Its truncated thresholds are nonnegative for the included layers, as \(5c_*/2<1\).

For \(\beta\ge26/19\), use the rows \(2x+2y\le1+O(1/q+1/n)\) and \(6z\le1+O(1/q+1/n)\), admissible from \(4/3\) and \(7/6\). The earliest physical set contributing to \(w\) fits in \([\beta,C-3\beta]\), up to endpoint rounding. Its thirteen-term sum omits \(N\), so the one-target endpoint bound gives
\[
 \beta w\le\max(N/13-\beta,C-3\beta-N/13)+O(1/n).
\]
Adding \(2\beta/3\) leaves at most 1, since \(\beta\ge26/19\) exceeds both \(16/13\) and \(495/364\). Combined with the central range and the preceding table this proves (1).
