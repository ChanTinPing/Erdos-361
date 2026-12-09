# Erdős #361: the exact lower limit

For a fixed real (c>0), let (F_c(n)) be the largest size of a subset of
([1,lfloor cnfloor]) whose distinct elements never form a subset summing
to (n). We give an explicit piecewise formula for the lower limit of
(F_c(n)/n), for every (c>0). This same lower limit is attained along any
sequence on which each fixed positive integer eventually divides (n).

For instance, at (c=1/3) the lower limit is (1/12); the upper limit is
(1/6). The unified Lean theorem combines the new lower-limit formula with
[Matijasevick's upper limit](https://arxiv.org/abs/2611.17205). This repository
does not claim the full set of subsequential limits or an exact finite-size
formula for every (0<c<1).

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
