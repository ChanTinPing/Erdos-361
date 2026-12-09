# JSP-000299: below n/5 at c=2/5, and a strict exclusion at 17n/90 for highly divisible targets

Let \(n\) be even, \(S\) a numerical semigroup with Frobenius number \(n\), \(a=\min(S\setminus\{0\})\), \(E=\lfloor2n/5\rfloor\), and \(A=S\cap[1,E]\). The previous large-multiplicity proof gave \(|A|\le n/12+O(1)\) for \(a\ge n/5\). We show:

1. This same absolute additive bound holds for every \(a\ge17n/90\).
2. There are absolute \(\delta,\gamma>0\) such that, along sufficiently large targets divisible by every integer through 5, if \(|a/n-17/90|\le\delta\), then \(|A|\le (1/12-\gamma)n\). In particular on highly divisible targets the leading \(n/12\) upper bound holds already for \(a/n\ge17/90-\delta\).

This does not determine the leading term for intermediate smaller multiplicities. There is no new Lean verification.

## 1. The explicit range a≥17n/90

Only the band \(17n/90\le a\le n/5\) needs attention. Let \(M=\max A,L=M-a,K=|A|\). The sets \(A\cup2A\) and \(n-(A\cup2A)\) are disjoint, as any meeting represents \(n\). The possible overlap of \(A\) and \(2A\) is contained in \([2a,M]\), so
\[
K+|2A|\le n/2-a+(M-2a)_++O(1).
\tag{1}
\]
Here the containing endpoints \(a,n-a\) are valid because \(a\le n/5\le n-2M\). If \(|2A|\ge3K-3\), then
\[
4K\le\max\{n/2-a,\ n/2+M-3a\}+O(1)\le n/3+O(1).
\]
The last inequality uses \(M\le2n/5\), \(a\ge17n/90\), and \(1/2+2/5-3(17/90)=1/3\).

Otherwise Freiman's \(3K-4\) theorem puts \(A\) in an arithmetic progression of step \(d\) and length at most \(|2A|-K+1\) (constant-sized \(K\) is trivial). Steps \(d\ge3\) give at most \((2n/5-17n/90)/3+1<n/12\) for large \(n\). If the progression is even of step 2, count just the even points in the union/reflection and overlap of (1): its upper bound halves up to \(O(1)\), implying \(K\le n/18+O(1)\) by \(|2A|\ge2K-1\). If the progression is odd of step 2, \(2A\) and \(n-2A\) are both even, disjoint, and lie in \([n/5,4n/5]\), so \(|2A|\le3n/20+O(1)\), implying \(K\le3n/40+O(1)\).

For step 1 the bound gives \(|2A|\ge K+L\). If \(M\ge2a\), (1) cancels \(M\), leaving \(K\le n/4-a+O(1)<n/12\). If \(M<2a\), it gives \(2K+M\le n/2+O(1)\) and hence the claim when \(M\ge n/3\). If \(M<n/4\), the interval bound \(K\le M-a+1\) suffices. For \(n/4\le M\le n/3\), use (2)–(3) of the previous large-multiplicity note with \(k=4,T_4=n-4a\). The three cases \(T_4<L\), \(L\le T_4\le3L\), \(3L<T_4\le4L\) respectively give
\[
K\le M+a-n/2+O(1),\quad K\le L/2+O(1),\quad K\le n/2-a-M+O(1).
\]
All three are below \(n/12\) with a fixed linear margin in this band. This completes the explicit range.

## 2. Boundary stability in the highly divisible case

Suppose \(n\to\infty\) through multiples of \(\operatorname{lcm}(1,2,3,4,5)=60\), \(a/n\to17/90\), and \(K/n\ge1/12-o(1)\). Near this limit the entire small-doubling branch \(|2A|\le3K-4\) above is impossible: the step 1 bounds for \(M\ge2a\) and \(M\le n/3\) have fixed margins except that \(2K+M\le n/2+O(1)\) with \(M\ge n/3\) could be sharp. In that exception \(M/n\to1/3\), so \(T_4/L\to (1-4(17/90))/(1/3-17/90)=22/13\in(1,3)\); the two-matchings bound \(K\le L/2+O(1)\) then has strict margin as well. The bound for steps at least 2 also has a strict margin, uniformly near \(17/90\).

Hence \(|2A|\ge3K-3\); (1) forces simultaneously
\[
M/n\longrightarrow2/5,\qquad K/n\longrightarrow1/12,\qquad |2A|=3K-3+o(n).
\tag{4}
\]
Indeed \(4K\le\max(n/2-a,n/2+M-3a)+O(1)\), the first term is strictly below \(n/3\) at the boundary, and the second reaches \(n/3\) only at \(M/n=2/5\). The upper and lower bounds for \(|2A|\) then give its asserted asymptotics.

By [Jin's inverse theorem, Theorem 1.4](https://jinr.people.charleston.edu/research/3k-3long.pdf#page=4), \(A\) lies in a progression of length \(2K+o(n)\) or a bi-arithmetic progression of size \(K+o(n)\). In the former case step 1 cannot span \(M-a=(19/90+o(1))n>2K+o(n)\); steps \(\ge2\) still contradict the parity/support margins above. In the latter case trim the two progressions to their first and last occupied points. They are disjoint, have the same step \(d\), and are missing only \(o(n)\) points of \(A\) combined. As they lie in a span of size \((19/90+o(1))n\) and have total size \((1/12+o(1))n\), \(d\le5\). On a subsequence keep \(d\) and the slopes' residues fixed and take limits of their endpoints after dividing by \(n\). Both intervals lie in \([\alpha,2/5]\), \(\alpha=17/90\), one reaches \(\alpha\), one reaches \(2/5\), and their total width is \(d/12\).

If a progression's limiting interval strictly contains \(1/j\) and \(j\) times its residue is \(n\bmod d=0\), then \(j\) distinct members can sum to \(n\): choose \(j-2\) points close to \(n/j\) and complete a pair of the correct residue in the dense interior, with linearly many pair choices versus \(o(n)\) holes. We will use the same pair argument with two points from one progression and one from the other if the target lies strictly within their corresponding mixed sum interval. Any such representation is forbidden even without the distinction of terms. Analyze the five steps.

* **\(d=5\):** combined width \(5/12\) with each width at most \(19/90\) forces the progression beginning at \(\alpha\) to extend past \(1/5\); its min is below \(1/5\), so five points represent \(n\).
* **\(d=4\):** if neither interval strictly contains \(1/4\), the two widths total at most \(2\max(1/4-\alpha,2/5-1/4)=3/10<1/3\), impossible. Otherwise use four points in one interval.
* **\(d=3\):** if neither strictly contains \(1/3\), then the interval reaching \(2/5\) lies above \(1/3\), while one reaching \(\alpha\) lies below. Their total width is at most \(2/5-\alpha=19/90<1/4\). Otherwise use three points in one interval.
* **\(d=2\):** if the two progressions have the same residue, all \(A\) is in one parity class, already excluded. Otherwise their doubles are progressions of even residue, so the bi-arithmetic-progression condition that the two doubles are disjoint implies their limiting real interiors are disjoint. If an interval strictly contains \(1/4\), use four points. Otherwise (since \(1/6>2/5-1/4\) and \(1/6>1/4-\alpha\)) there must be a lower interval from \(\alpha\) to \(\le1/4\), and an upper interval from \(\ge1/4\) to \(2/5\). The upper width is at least \(1/6-(1/4-\alpha)=19/180\), so its lower endpoint is at most \(53/180<1/3\); if it has even residue, use three points in it. If it is odd, the lower interval is even. The maximum mixed sum of two upper and one lower is strictly above 1: the lower upper endpoint exceeds \(1/5\), since otherwise the combined width is at most \((1/5-\alpha)+(2/5-1/4)=29/180<1/6\). The mixed minimum is below 1, by the bound on the upper lower endpoint and the fixed lower endpoint \(\alpha\). Thus the mixed sum covers \(n\) in the correct parity.
* **\(d=1\):** the interval from \(\alpha\) cannot strictly contain \(1/5\), and the interval reaching \(2/5\) cannot strictly contain \(1/3\); otherwise use respectively five or three points. They must therefore be different intervals, and their combined width is at most \((1/5-\alpha)+(2/5-1/3)=7/90<1/12\), contradiction.

Every case contradicts (4). The existence of fixed \(\delta,\gamma>0\) follows by taking a contrary sequence with both errors tending to zero. Combined with part 1 this extends the leading upper range strictly below \(17n/90\) for the prescribed highly divisible sequence. The constants from Jin and compactness were not evaluated.
