# JSP-000299 · Lean development

The aim is the exact lower limit of the maximum cardinality of a subset of
`[1, ⌊c n⌋]` with no **distinct** subset summing to `n`, divided by `n`,
for every fixed real `c>0`. This is the first request of Problem 9.3 in
[Matijasevick](https://arxiv.org/html/2611.17205v1#S9). It is **not** the full
cluster set, its finiteness, or a formula for every finite `n`.

The root module `JSP000299` exports `JSP000299.original_extremum_limits`,
which states **both** the exact lower and upper limits directly with
the original maximum `Erdos361.Statement.F`, the real-cap floor, and
normalization by `n`. There is no profile or divisibility hypothesis.
The new lower-limit formula is `JSP000299.benchmark` in
[`Definitions.lean`](JSP000299/Definitions.lean): the lower-half formula,
its exact reflection, and the linear formula for `c ≥ 1`.
The upper limit is `c/2` for `0<c<1` and `c−1/2` for `c≥1`, assembled
from the verified Matijasevick asymptotic theorems in the pinned dependency.

The standalone lower-limit exports `JSP000299.exact_liminf : ExactLiminf`
and `JSP000299.original_extremum_liminf` remain available. In addition,
`JSP000299.deep_exact : DeepExact` and
`JSP000299.original_extremum_tendsto_on_deeply_divisible` show convergence
to the lower-limit formula along **every** sequence of targets that tends
to infinity and is eventually divisible by each fixed positive integer.
The [mathematical proof map](../paper/supplement.pdf)
gives the corresponding argument and case decomposition.

Current verified original endpoints:

- `liminf_density_to_one_quarter`: every real `0 < c ≤ 1/4`, including
  `liminf_density_smallCrossCap` at all integer-indexed crossings `m ≥ 5`.
- `liminf_density_reflect_cap`: for each `1/2 ≤ c < 1`, the original
  liminf at `c` equals the liminf at `1-c` plus `c-1/2`. Consequently
  `liminf_density_from_three_quarters` verifies every `3/4 ≤ c < 1`.
- `liminf_density_first_crossing` and `liminf_density_first_crossing_reflected`:
  `c=79/280` has lower limit `1/20`, and `c=201/280` has lower limit `15/56`.
- `liminf_density_quarter_to_two_sevenths` and
  `liminf_density_five_sevenths_to_three_quarters`: every real
  `1/4 ≤ c ≤ 2/7` and `5/7 ≤ c ≤ 3/4`, respectively.
- `liminf_density_second_crossing` and `liminf_density_second_crossing_reflected`:
  `c=921/3080` has lower limit `3/56`, and `c=2159/3080` has lower limit `14/55`.
- `liminf_density_to_three_tenths` and `liminf_density_from_seven_tenths`:
  every real `0 < c ≤ 3/10` and `7/10 ≤ c < 1`, respectively.
- `liminf_density_third_crossing` and `liminf_density_third_crossing_reflected`:
  `c=67/220` has lower limit `3/55`, and `c=153/220` has lower limit `1/4`.
- `liminf_density_to_one_third` and `liminf_density_from_two_thirds`:
  every real `0 < c ≤ 1/3` and `2/3 ≤ c < 1`, respectively.
- `liminf_density_fourth_crossing` and `liminf_density_fourth_crossing_reflected`:
  `c=23/60` has lower limit `1/12`, and `c=37/60` has lower limit `1/5`.
- `liminf_density_to_two_fifths` and `liminf_density_from_three_fifths`:
  every real `0 < c ≤ 2/5` and `3/5 ≤ c < 1`, respectively.
- `liminf_density_eq_benchmark_cge_one`: every `c ≥ 1`, using the
  pinned upstream finite large-cap result.

- `liminf_density_fifth_crossing` and `liminf_density_fifth_crossing_reflected`:
  `c=59/140` has lower limit `1/10`, and `c=81/140` has lower limit `5/28`.
- `liminf_density_to_three_sevenths` and `liminf_density_from_four_sevenths`:
  every real `0 < c ≤ 3/7` and `4/7 ≤ c < 1`, respectively.

- `liminf_density_last_crossing` and `liminf_density_last_crossing_reflected`:
  `c=37/84` has lower limit `3/28`, and `c=47/84` has lower limit `1/6`.
- `original_extremum_liminf` verifies all real `c>0` with no gap.

`VerifyAllOriginalLimits.lean` uses the project root to print the combined
theorem, the deeply divisible limit theorem, and their axiom dependencies.
No result about the whole cluster set or the exact finite-n extremum is asserted here.

## Local replay

Use Linux/WSL with Lean **4.31.0**. The committed Lake manifest pins Mathlib
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and the exact upstream Erdős #361
release. From this directory:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build JSP000299
LEAN_NUM_THREADS=1 lake env lean -j 1 -M 7168 VerifyAllOriginalLimits.lean
```

On a machine shared by multiple workers, serialize builds with one `flock`.
The project's Lean arguments use a single worker thread and a 7168 MiB
Lean-level memory setting. No GitHub Actions run is needed.

## Verified clean project build

The released Lean files are identical to the inputs of a clean project build on
Linux with Lean 4.31.0 (2026-12-08 UTC). From an empty project build directory,
with the pinned package cache already present, Lake compiled 449 project
modules and completed 9,016 jobs (exit 0). The subsequent
`VerifyAllOriginalLimits.lean` executed with exit 0 and reported only
`propext`, `Classical.choice`, and `Quot.sound` for all four audited endpoints.
Verify the released Lean inputs against `SHA256SUMS` before repeating the build.
No fresh rebuild of the Mathlib dependency cache is asserted.

## Dependencies and verification boundaries

- [Matijasevick's prior Lean source](https://github.com/matejasevick/erdos361/tree/27f45e7f84894993c1471e952608319aebc53eee)
  is MIT-licensed. Reuse its identical distinct-subset definitions, Mathlib Roth,
  and the bounded-repetition distinctification mechanism. Its asymptotic
  upper bounds and odd-index limit give the upper-limit half of
  `original_extremum_limits`; its known eleven original endpoints do not
  state the new all-cap lower-limit result.
- The Kneser route uses only the `Kneser.lean` and `MulStab.lean` closure from
  [Bakšys and Dillies, pinned to the same toolchain](https://github.com/YaelDillies/misc-yd/tree/bb291f0cf0b2ebeb6dae6d36ea05b7ea37eb4f42/MiscYD/AddCombi/Kneser).
  These are Apache-2.0 sources; do not import that project's experimental
  alternative proof. The additive theorem is `Finset.add_kneser`.
- The [Lev exact interval](https://arxiv.org/pdf/2110.03554), Theorem 10(i)
  (the author's later formulation of his 1997 theorem), applies with
  `m ≥ 2κ`: if the normalized set has minimum zero, maximum `ℓ`, size `p≥3`,
  gcd one, and `ℓ−1 = κ(p−2)+r` with `0≤r<p−2`, then the repeated
  `m`-fold sumset contains the interval with distance
  `κ(ℓ−p+1+r)` from each endpoint. This equals
  `κ(2ℓ−2−(κ+1)(p−2))`. The [2005 restatement](https://math.haifa.ac.il/seva/Papers/BLInts.pdf#page=2)
  only asserts `m>2κ`; do not weaken the input needed at equality in the
  current proofs. The prior formal `freiman_3k3` is just a doubling
  cardinality lower bound and is not a substitute for this interval theorem.
- A kernel-checked rational certificate proves exactly its stated inequality.
  It must be connected to the finite residue/counting hypotheses and to a
  complete case cover before counting it toward the full theorem.
