import JSP000299.ExactOriginal
import Erdos361.Asymptotics

/-!
# Both extremal limits for JSP-000299 / Erdős #361

The lower-limit formula is the new `ExactOriginal` theorem. For the upper
limit, reuse Matijasevick's `Fc_upper_s1`, `Fc_limit_odd`, and
`Fc_limit_cge1` in Part 4 of the already pinned MIT dependency:
https://github.com/matejasevick/erdos361/blob/27f45e7f84894993c1471e952608319aebc53eee/Erdos361/Asymptotics.lean

The only new upper-limit proof here is the order-topological assembly:
an eventual upper bound and the attaining odd subsequence yield a
limsup equality, and an ordinary limit yields its own limsup. Both
components use the exact same `Erdos361.Statement.F`.
-/

open Filter Topology

namespace JSP000299

/-- The upper limit of the original normalized extremum. The two
branches agree at the shared endpoint `c = 1`. -/
noncomputable def upperBenchmark (c : ℝ) : ℝ :=
  if 1 ≤ c then c - 1 / 2 else c / 2

/-- For caps below one, Matijasevick's sharp all-index bound and the odd
subsequence already determine the unrestricted upper limit. -/
theorem limsup_density_eq_upperBenchmark (c : ℝ) (hc : 0 < c) :
    Filter.limsup (density c) atTop = upperBenchmark c := by
  by_cases hlarge : 1 ≤ c
  · rw [upperBenchmark, if_pos hlarge]
    exact (Erdos361Asymptotics.Fc_limit_cge1 c hlarge).limsup_eq
  have hc1 : c ≤ 1 := (lt_of_not_ge hlarge).le
  rw [upperBenchmark, if_neg hlarge]
  have hu : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (density c) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (density_le_cap hc.le))
  have hl : IsBoundedUnder (· ≥ ·) (atTop : Filter ℕ) (density c) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun _ => by unfold density; positivity))
  apply le_antisymm
  · by_contra! h
    let ε := (Filter.limsup (density c) atTop - c / 2) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith only [h]
    obtain ⟨N, hN⟩ := Erdos361Asymptotics.Fc_upper_s1 c hc hc1 ε hε
    have hEv : ∀ᶠ n in atTop, density c n ≤ c / 2 + ε := by
      filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hp
      exact (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < n)).2 (hN n hn)
    have hL := limsup_le_of_le hl.isCoboundedUnder_le hEv
    dsimp only [ε] at hL
    linarith only [h, hL]
  · have hOdd : Tendsto (fun k : ℕ => density c (2 * k + 1)) atTop (𝓝 (c / 2)) :=
      Erdos361Asymptotics.Fc_limit_odd c hc hc1
    have ht : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
      refine tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono ?_)
      intro k hk
      omega
    exact le_limsup_of_le hu (fun b hb => le_of_tendsto hOdd (ht.eventually hb))

/-- The exact upper limit, stated in the upstream original extremum
with the floor and normalization visible. -/
theorem original_extremum_limsup (c : ℝ) (hc : 0 < c) :
    Filter.limsup
      (fun n : ℕ => (Erdos361.Statement.F ⌊c * (n : ℝ)⌋₊ n : ℝ) / (n : ℝ))
      atTop = upperBenchmark c :=
  limsup_density_eq_upperBenchmark c hc

/-- Both original formulas, for every positive real cap and the exact
same normalized distinct-subset extremum. -/
theorem original_extremum_limits (c : ℝ) (hc : 0 < c) :
    let d := fun n : ℕ => (Erdos361.Statement.F ⌊c * (n : ℝ)⌋₊ n : ℝ) / (n : ℝ)
    Filter.liminf d atTop = benchmark c ∧ Filter.limsup d atTop = upperBenchmark c :=
  ⟨original_extremum_liminf c hc, original_extremum_limsup c hc⟩

#print axioms original_extremum_limsup
#print axioms original_extremum_limits

end JSP000299
