import JSP000299.LowerBounds.IntervalLimit
import JSP000299.AperyLimit
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace JSP000299

/-- The small-cap crossing of the constant and slope-one lower constructions. -/
noncomputable def smallCrossCap (m : ℕ) : ℝ :=
  ((m : ℝ)+2)/((m : ℝ)*((m : ℝ)+1))

noncomputable def smallCrossValue (m : ℕ) : ℝ :=
  1/((m : ℝ)*((m : ℝ)+1))

theorem smallCrossCap_pos (m : ℕ) (hm : 0 < m) : 0 < smallCrossCap m := by
  unfold smallCrossCap
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  positivity

theorem smallCrossCap_ge_inv (m : ℕ) (hm : 0 < m) : 1/(m : ℝ) ≤ smallCrossCap m := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold smallCrossCap
  apply (le_div_iff₀ (by positivity)).2
  rw [← mul_assoc,div_mul_cancel₀ 1 h.ne',one_mul]
  linarith

theorem smallCrossCap_le_quarter (m : ℕ) (hm : 5 ≤ m) : smallCrossCap m ≤ 1/4 := by
  have h : 5 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hg := mul_nonneg (show 0 ≤ (m : ℝ)-5 by linarith) (show 0 ≤ (m : ℝ)+2 by linarith)
  unfold smallCrossCap
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hg]

theorem benchmark_smallCrossCap (m : ℕ) (hm : 5 ≤ m) :
    benchmark (smallCrossCap m)=smallCrossValue m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcap := smallCrossCap_le_quarter m hm
  have hinv : (1:ℝ)/smallCrossCap m = (m : ℝ)-1+2/((m : ℝ)+2) := by
    unfold smallCrossCap
    have hn : (m : ℝ)+2≠0 := by positivity
    field_simp<;> ring
  have hceil : ⌈(1:ℝ)/smallCrossCap m⌉₊ = m := by
    apply (Nat.ceil_eq_iff (show m≠0 by omega)).2
    rw [hinv,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
    have hpos : 0 < 2/((m : ℝ)+2) := by positivity
    have hle : (2:ℝ)/((m : ℝ)+2) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    constructor<;> linarith
  have he : smallCrossCap m-1/(m : ℝ)=smallCrossValue m := by
    unfold smallCrossCap smallCrossValue
    field_simp<;> ring
  rw [benchmark, if_neg (show ¬1 ≤ smallCrossCap m by linarith), if_pos (show smallCrossCap m ≤ 1/2 by linarith),
    lowerHalf, if_pos hcap, hceil]
  change max (smallCrossValue m) (smallCrossCap m-1/(m:ℝ))=smallCrossValue m
  rw [he, max_self]

/-- The full one-open-band construction fits at every crossing and
gives the matching globally eventual lower bound, independently of n's
divisor class. The lost integer endpoint costs at most one point. -/
theorem eventually_density_lower_at_smallCrossCap (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, smallCrossValue m-ε ≤ density (smallCrossCap m) n := by
  have hnatTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hnatTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hinv.eventually (gt_mem_nhds hε)] with n hn hnε
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let L := n/(m+1)+1
  let U := (n-1)/m
  let P := Finset.Icc L U
  let E := ⌊smallCrossCap m*(n : ℝ)⌋₊
  have hUup : (U : ℝ) ≤ (n : ℝ)/(m : ℝ) := by
    apply (le_div_iff₀ hmR).mpr
    have hh : U*m ≤ n := (Nat.div_mul_le_self (n-1) m).trans (Nat.sub_le n 1)
    exact_mod_cast hh
  have hUlo : (n : ℝ)/(m : ℝ)-1 ≤ (U : ℝ) := by
    have h := Nat.mod_add_div (n-1) m
    have hrem := Nat.mod_lt (n-1) hm
    have hh : n ≤ U*m+m := by
      dsimp only [U]
      rw [Nat.mul_comm ((n-1)/m) m]
      omega
    have hhR : (n : ℝ) ≤ (U : ℝ)*(m : ℝ)+(m : ℝ) := by exact_mod_cast hh
    have H : (n : ℝ)/(m:ℝ) ≤ (U:ℝ)+1 :=
      (div_le_iff₀ hmR).2 (by rw [add_mul,one_mul]; exact hhR)
    linarith
  have hLup : (L : ℝ) ≤ (n : ℝ)/((m : ℝ)+1)+1 := by
    have hm1 : 0 < (m : ℝ)+1 := by positivity
    have hh : ((n/(m+1) : ℕ) : ℝ) ≤ (n : ℝ)/((m : ℝ)+1) :=
      (le_div_iff₀ hm1).2 (by exact_mod_cast Nat.div_mul_le_self n (m+1))
    exact_mod_cast add_le_add hh (le_rfl (a:=(1:ℝ)))
  have hUE : U ≤ E := by
    apply Nat.le_floor
    have h := mul_le_mul_of_nonneg_right (smallCrossCap_ge_inv m hm) hnR.le
    have he : 1/(m : ℝ)*(n : ℝ)=(n : ℝ)/(m : ℝ) := by ring
    rw [he] at h
    exact hUup.trans h
  have hPcap : P⊆Finset.Icc 1 E := by
    intro x hx
    have hh := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le (n/(m+1)))).trans hh.1, hh.2.trans hUE⟩
  have hPS : ∀ x∈P, x∈intervalMonoid n m := by
    intro x hx
    exact intervalMonoid_mem_iff_list.mpr ⟨[x],
      fun y hy => by
        have e := List.mem_singleton.mp hy
        subst y
        exact (mem_openGenerators_iff_bounds hn hm).mpr (Finset.mem_Icc.mp hx),
      by simp⟩
  have havoid := avoids_of_subset_submonoid n (intervalMonoid n m)
    (target_not_mem_intervalMonoid hn) P hPS
  have hb := extremum_ge_card P hPcap havoid
  have hc : (U : ℝ)+1-(L : ℝ) ≤ (P.card : ℝ) := by
    change _ ≤ ((Finset.Icc L U).card : ℝ)
    rw [Nat.card_Icc]
    by_cases h : L ≤ U+1
    · rw [Nat.cast_sub h]; push_cast; rfl
    · have hR : (U : ℝ)+1 ≤ (L : ℝ) := by exact_mod_cast (show U+1 ≤ L by omega)
      have H : 0 ≤ ((U+1-L : ℕ) : ℝ) := by positivity
      linarith
  have he : (n : ℝ)/(m : ℝ)-(n : ℝ)/((m : ℝ)+1) =
      smallCrossValue m*(n : ℝ) := by
    unfold smallCrossValue
    field_simp<;> ring
  have hfinal : smallCrossValue m*(n : ℝ)-1 ≤ (extremum E n : ℝ) := by
    have h' : (P.card : ℝ) ≤ (extremum E n : ℝ) := by exact_mod_cast hb
    linarith only [hUlo,hLup,hc,he,h']
  change smallCrossValue m-ε ≤ (extremum E n : ℝ)/(n : ℝ)
  apply (le_div_iff₀ hnR).2
  have hh := (div_lt_iff₀ hnR).1 hnε
  nlinarith only [hfinal,hh]

end JSP000299
