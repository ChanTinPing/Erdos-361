# One and two Apéry layers at the first central crossing \(23/60\)

At \(c=23/60\), the single-interval envelope gives \(1/12\) as the candidate unrestricted lower limit. For any numerical semigroup \(S\) of Frobenius number \(n\), write \(a=\min(S\setminus\{0\})\), \(E=\lfloor cn\rfloor\), and \(q=\operatorname{snd}(n)\). Here we prove
\[
 |S\cap[1,E]|\le n/12+O(n/q+1)
 \qquad\text{when }a\ge cn/3. \tag{1}
\]
This is the one-/two-layer part of the candidate upper only. Smaller multiplicities are not covered here. No Lean verification is claimed.

Scale positions and counts in units \(n/12\). Thus \(N=12,C=23/5,\beta=12a/n\). If \(n\) is odd then \(q=2\) and the permitted error absorbs the count; assume \(n\) even. We use the enlarged-window Apéry bound with arbitrary scaled thresholds of sum \(\le N+\beta\), by flooring and reducing each integer cutoff by one when necessary. The sum of their normalized residue counts is at most \(1+O(1/q+1/n)\). Also \(V(t)-V(s)\le(t-s)/\beta+O(1/n)\) for \(t\ge s\), since entries occur only at integer Apéry minima.

For \(\beta\in[C/2,3]\), there is a single nontrivial layer. Three copies of cap \(C\) are admissible since \(3C-N=9/5<C/2\), giving the scaled upper \(\beta/3\le1\) up to the allowed error. For \(\beta\ge3\), use the one-target endpoint bound with three summands on the selected set, giving \(\max(4-\beta,C-4)\le1\) up to rounding (or the selected set is empty).

For \(C/3\le\beta\le C/2\), put \(x=V(C),y=V(C-\beta)\). The scaled count is \(\beta(x+y)+O(1/n)\). In \(\beta\le8/5\) the rows \(2x+y\le1+O(1/q+1/n)\) and \(4y\le1+O(1/q+1/n)\) imply \(x+y\le5/8+O(1/q+1/n)\). For \(8/5\le\beta\le9/5\), let \(s=N+\beta-2C\). The row \(2x+V(s)\le1+O(1/q+1/n)\) and \(\beta(x-V(s))\le C-s+O(1/n)=9/5-\beta+O(1/n)\) give \(\beta x\le3/5+O(1/q+1/n)\). Also \(x+3y\le1+O(1/q+1/n)\) is admissible from \(\beta=8/5\). Therefore the scaled total is at most \(2/5+\beta/3+O(1/q+1/n)\le1+O(1/q+1/n)\).

Let \(P=S\cap[a,E-a]\) be the earliest physical part and \(U=S\cap(E-a,E]\) the rest. Write \(w=12|P|/n\) and \(L_P\) for its scaled span. All nonzero residues in the second layer have representatives in \(P\), so \(\beta y\le w+O(1/n)\). For \(\beta\ge9/5\), \(3x\le1+O(1/q+1/n)\), giving scaled upper \(\beta/3+w+O(1/q+1/n)\). The five-term endpoint rule on \(P\subset[\beta,C-\beta]\) gives \(w\le12/5-\beta+O(1/n)\): the other distance from center \(12/5\) is smaller as \(C<24/5\). This pays the full upper when \(\beta\ge21/10\).

It remains that \(9/5\le\beta\le21/10\). Under failure of (1) beyond a sufficiently large absolute error constant, \(w>1-\beta/3\) with any fixed absolute \(O(1/n)\) margin desired at endpoints. Also \(L_P\le C-2\beta\). Since \(C-2\beta<3(1-\beta/3)\), the difference gcd \(g\) of \(P\) is at most 2. For \(g=2\), the physical step-2 capacity already contradicts \(w>1-\beta/3\) if \(\beta\ge39/20\). In the rest, normalize \(P\) by subtracting its least member \(a\) and dividing by \(g\). [Lev's exact interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) has parameter \(\kappa\le2\) for \(g=1\) and \(\kappa\le1\) for \(g=2\), by the same span and mass inequalities. With \(h=\beta+L_P\), the \(k\)-fold interval runs from \(k\beta+B\) to \(kh-B\) in class \(ka\bmod g\), where \(B=\kappa(2L_P-g(\kappa+1)w)+O(1/n)\); \(L_P\ge gw-O(1/n)\).

- If \(g=1,\kappa=2\), use \(k=5\): the left is at most \(2(2C-3)-\beta+O(1/n)=62/5-\beta+O(1/n)<12\), and the right is at least \(5\beta+8w-O(1/n)>8+7\beta/3>12\). So \(n\in5P\).
- If \(g=2\) and \(a\) is even, also use \(k=5\) with \(B=2L_P-4w+O(1/n)\): the left is at most \(2C-4+(7/3)\beta+O(1/n)<12\) and the right at least \(5\beta+10w-O(1/n)>12\). If \(a\) is odd, use \(k=6\): the left is at most \(2C-4+(10/3)\beta+O(1/n)<12\) for \(\beta<39/20\), and the right at least \(6\beta+12w-O(1/n)>12\). Both cases give the correct even residue, impossible.

Only \(g=1,\kappa=1\) remains. Write \(B=2L_P-2w+O(1/n)\). The five-fold left endpoint is below 12 and the six-fold right is above 12, by \(L_P\le C-2\beta,\ w>1-\beta/3\). To omit 12 therefore requires
\[
 5\beta+3L_P+2w\le12+O(1/n),\qquad
 6\beta+2L_P-2w\ge12-O(1/n).
\]
Eliminating \(L_P\) gives \(5w\le4\beta-6+O(1/n)\). Together with the failure lower bound this forces \(\beta\ge33/17-O(1/n)\). Also \(w\le2/5+O(1/n)\): use this new inequality for \(\beta\le2\) and the five-term endpoint \(w\le12/5-\beta+O(1/n)\) for \(\beta\ge2\).

The mixed sums \(3P+2b\) and \(4P+b\) exclude each upper point \(b\) in the respective intervals
\[
 [(12-3h+B)/2,(12-3\beta-B)/2],\qquad
 [12-4h+B,12-4\beta-B].
\]
The first starts below \(C-\beta\), since \(3h-B\ge3\beta+3w-O(1/n)>3+2\beta-O(1/n)\), giving a left endpoint at most \(9/2-\beta+O(1/n)<C-\beta\). The intervals meet, since \(8h-3\beta-3B\ge5\beta+8w-O(1/n)>8+7\beta/3>12\). The second ends above \(17/5\): the five-fold right-end bound yields
\[
 12-4\beta-B
 \ \ge\ 4-\tfrac23\beta+\tfrac{10}{3}w-O(1/n)
 \ >\ 22/3-\tfrac{16}{9}\beta-O(1/n)
 \ \ge\ 18/5-O(1/n).
\]
In the reverse overlap direction the second ends above the first's start because \(C-\beta<17/5\). Thus all upper points up to \(17/5\) are excluded apart from \(O(1)\) possible integer edge points. The three-term endpoint bound on the remainder at center 4 gives scaled size at most \(3/5+O(1/n)\), since both endpoint distances in \([17/5,C]\) equal \(3/5\). Adding \(w\le2/5+O(1/n)\) proves (1).
