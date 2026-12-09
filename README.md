# Erdős #361: exact lower and upper limits

For **every fixed real $c>0$**, we give the **exact lower and upper limits** of
$F_c(n)/n$ as $n$ tends to infinity, and verify both in one Lean theorem,
[`JSP000299.original_extremum_limits`](lean/JSP000299/ExactExtremalLimits.lean).
Here $F_c(n)$ is the maximum size of a subset of $\{1,\ldots,\lfloor cn\rfloor\}$
with no subset of distinct elements summing to $n$.

For example, when $c=1/3$, the lower limit is $1/12$ and the upper limit is $1/6$.

**What is new.** This work gives the explicit piecewise lower-limit formula
and its Lean proof. The lower limit is attained along every sequence of targets
tending to infinity on which each fixed positive integer eventually divides the
target. The upper limit is $c/2$ for $0<c<1$ and $c-1/2$ for $c\ge1$, by
[Matijasevick's prior result](https://arxiv.org/abs/2611.17205), reused in the
unified Lean theorem.

Knowing the two endpoints does not determine the full set of subsequential
limits or give an exact formula at every finite $n$ for $0<c<1$.

- [Manuscript](paper/main.pdf) ([LaTeX](paper/main.tex))
- [中文稿](paper-zh/main-zh.pdf)
- [Proof supplement](paper/supplement.pdf) and [exact certificate inputs](evidence/README.md)
- [Lean sources, statement, and replay instructions](lean/README.md)

## Lean replay

The project includes the exact 449 source modules in the successful clean
project rebuild and a standalone endpoint audit. It pins Lean 4.31.0 and
Mathlib; the previously published upper limit is imported
from the pinned upstream Erdős #361 project. With Elan and Lake installed:

```sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build JSP000299
LEAN_NUM_THREADS=1 lake env lean -j 1 -M 7168 VerifyAllOriginalLimits.lean
```

The checked endpoints depend only on `propext`, `Classical.choice`, and
`Quot.sound`, not `sorryAx`. The clean project build used an existing pinned
dependency cache, rather than rebuilding Mathlib from scratch.
