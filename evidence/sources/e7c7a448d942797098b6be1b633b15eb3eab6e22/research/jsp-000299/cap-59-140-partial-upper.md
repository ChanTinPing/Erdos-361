# The 59/140 cap: certified parts of the upper bound

For JSP-000299 / Erdős #361 let \(E=\lfloor 59n/140\rfloor\). This note gives an all-target lower bound \(F(n,E)\ge n/10-O(1)\) and proves the matching upper to first order for several multiplicity ranges on every sequence \(\operatorname{snd}(n)\to\infty\). **It does not yet prove this cap's liminf:** four explicit multiplicity intervals below are left open. Proofs use the uniform distinct-to-semigroup transfer only after bounding the unrestricted count in numerical semigroups of Frobenius number \(n\).

## 1. All-target constructions and small multiplicity

Let \(c=59/140\). Integers in \(I=(n/6,n/5)\) generate a semigroup head avoiding \(n\): at most five generators total less than \(n\), and at least six total more. The bands \(I,2I\) lie below this cap and contribute \(n/10+O(1)\). Independently, generators in \(J=(n/8,n/7)\) avoid \(n\) for the same seven/eight count reason; \(J,2J,3J\) truncated at \(cn\) give scaled density \(3/56+c-3/8=1/10\). The intervals here are open before the cap and their discrete sums are integer intervals, so endpoints cost only \(O(1)\). Both constructions apply to every \(n\), hence also to its original distinct-set problem.

Put \(a=\min(S\setminus\{0\})\), \(\alpha=a/n\), \(K=|S\cap[1,E]|\), and \(\Phi=\int_0^c |R(tn)|/a\,dt\), where \(R\) is the Apéry sublevel modulo \(a\). On deep-divisibility sequences the Kneser inequality bounds the sum of the sublevel densities by \(1+o(1)\) for any fixed number of nonnegative thresholds totaling at most 1. Take \(x=1/2-c=11/140\). On \([x,c]\), take four uniform coordinates as two reflected pairs; their sum is \(2(x+c)=1\). On \([0,x]\), take 25 uniform coordinates as eleven reflected pairs and one permuted balanced triple: the sum is \(25x/2<1\). For the triple start with \((V,x/2+V,x-2V)\), \(V\) uniform on \([0,x/2]\), and permute. Its combined marginal is three uniform copies. Applying the two bounds and adding yields
\[
 \Phi\le(c-x)/4+x/25+o(1)=311/3500+o(1).
\]
The sharp separate integer rounding bound \(3\alpha/8+O(1/n)\) from the same Apéry reference holds for any \(c\le1/2\): at most half the residues are active because their reflected sets omit the target modulo \(a\), and the additive rounding corrections are distinct elements of the \(1/a\)-grid. Thus \(K/n\le1/10+o(1)\) for \(\alpha\le26/875\).

## 2. One or two layers

Use units \(n/10\), with scaled cap \(C=59/14\), target 10, and \(\beta=10\alpha\). A fixed positive excess over scaled count 1 forces the **gap**
\[
 [D,3]\cap S=\varnothing,\qquad D=(10-3\beta)/2,
\]
with intervals here understood in scaled positions. Indeed if a positive \(b\in S\) has normalized value \(\widetilde b=10b/n\) in that interval, truncate the integer cap to \(\min(E,\lfloor(n+b-1)/3\rfloor)<a+b\), where the last inequality follows from the lower endpoint for \(b\). All positive points below the new cap are distinct modulo \(b\) (their actual minimum remains \(a\)). Three copies of the sublevel modulo \(b\) omit the target in the enlarged \(n+b\) window. Kneser and restoring the integer positions lost yield scaled upper \(\max(\widetilde b/3,C-10/3)+o(1)\le1+o(1)\), with uniform error because the stabilizer index does not divide \(n\). For \(2\le\beta\le3\), \(a\) itself enters this gap. Above \(\beta=3\), the three-summand endpoint rule bounds the count by \(\max(10/3-\beta,C-10/3)+o(1)<1+o(1)\).

For the two-layer interval \(\beta\in[C/3,8/5]\), use the enlarged-window rows \((2,1)/2+(0,4)/8\) on sublevel densities \(x_i=|R(E-ia)|/a\). Their admissibility thresholds are respectively \(37/28\) and \(48/35\), both below \(C/3\); the total coefficient is one on each layer. Thus \(10K/n\le5\beta/8+o(1)\le1+o(1)\).

Now assume \(8/5\le\beta<2\). The gap applies, and \(D<C-\beta<3\). For \(P=S\cap[a,E-a]\) and \(U=S\cap(E-a,E]\), their scaled support is \(P\subset[\beta,D]\), \(U\subset(3,C]\) up to endpoint rounding. Write \(w=10|P|/n\), \(L_P=10(\max P-a)/n\). Row \((2,1)\) gives upper \(\beta/2+w/2+o(1)\) for the whole scaled count; thus a fixed positive excess forces \(w>2-\beta\) with fixed margin in a limiting sequence. In particular \(P\) contains \(a\), and \(L_P\le D-\beta=(5/2)(2-\beta)\) implies difference gcd \(g\le2\). On subtracting \(a\) and dividing by \(g\), the [Lev interval theorem](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2) has \(\kappa\le2\) for \(g=1\), \(\kappa\le1\) for \(g=2\). The \(k\)-fold sum for the \(k\)'s below fills its class \(ka\bmod g\) between \(k\beta+B\) and \(k(\beta+L_P)-B\), with \(B=\kappa(2L_P-g(\kappa+1)w)+O(1/n)\) and \(L_P\ge gw-O(1/n)\). A full interval after normalization is immediate.

- For \(g=1\), \(5P\) contains 10. With \(\kappa=2\) its left endpoint is \(\le8+\beta+o(1)\), right \(\ge5\beta+7w-o(1)\); with \(\kappa=1\) its left is \(\le6+2\beta+o(1)\), right \(\ge5\beta+5w-o(1)\). These put the target strictly inside. A limiting \(\beta=2\) is already excluded by \(w\le D-\beta+o(1)\) and fixed excess.
- If \(g=2\) and \(a\) is even, \(5P\) contains the even target, since the endpoints are \(\le2+4\beta+o(1)\), \(\ge5\beta+10w-o(1)\), respectively. We may assume \(n\) even, as it is eventually on all deep-divisibility sequences.
- If \(g=2\) and \(a\) is odd, \(P\) lies in one parity and \(w\le(5/4)(2-\beta)+o(1)\). For \(\beta\ge40/21\) this is at most \(5/42+o(1)\); all of \(U\) has three-summand endpoint bound \(C-10/3=37/42\). Otherwise \(3P\) contains the odd integers in the scaled interval \([2+2\beta,12-3\beta]\), ignoring \(O(1)\) edge positions, so \(3P+b\) excludes odd \(b\in[3\beta-2,8-2\beta]\). The surviving odd \(U\) has scaled size at most \(((3\beta-5)_++(C-8+2\beta)_+)/2+o(1)\). For even \(U\), divide by 2 and use the three-summand endpoint bound, giving \(37/84+o(1)\). The sum of these and the bound for \(w\) is convex on \([8/5,40/21]\); its endpoint values are \(79/84\) and \(13/14\), both below 1.

All one- and two-layer multiplicities are therefore covered.

## 3. Rigorous intermediate-layer certificate, with explicit holes

In each \(\alpha\) cell with \(c/(L+1)\le \alpha\le c/L\), put \(z_i=|R(E-ia)|/n\), \(0\le i<L\). The total count is \(\sum_i z_i+O(1/n)\) after division by \(n\). The enlarged-window Kneser rows at their exact admissible left endpoints give \(\sum_i u_i z_i\le\alpha+o(1)\). Auxiliary rows include monotonicity and both the physical interval and the one-target endpoint rule on the **whole tail** \(S\cap[a,E-ia]\), whose count divided by \(n\) is \(\sum_{j\ge i} z_j+O(1/n)\). This just counts the same Apéry progressions with a shorter cap. To use the endpoint rule, the relevant bound on this tail is \(\max(1/k-\alpha,c-i\alpha-1/k)\); each cell is split at crossings where its active affine branch changes. Thresholds can be decreased by one to make the enlarged-window inequality strict.

The fixed verifier, adapted from the third-cap grid, proposes nonnegative weights with SciPy, then checks exact rational coefficient coverage and the resulting affine bound at both endpoints. Fixed readback gives **294 proved cells**, maximum \(1/10\), and **17 omitted cells**, grouped below in scaled \(\beta\). The check proves adjacency to both \(c/15\) and \(c/3\); the former overlaps the analytic small-\(\alpha\) interval, and the latter meets the two-layer argument. Only these pieces remain:

| Layers | Remaining \(\beta\) intervals |
| :--- | :--- |
| 3 | \([31/28,37/28]\) |
| 4 | \([107/112,48/49]\), \([251/252,59/56]\) |
| 5 | \([123/154,59/70]\) |

An endpoint shared with a proved cell is already covered at that endpoint; listing these as closed intervals is a concise account of the missing overlap. Neither a scan of generator intervals nor the failure of these particular linear rows settles the remaining strata. No Lean verification is claimed.
