import JSP000299.SmallCapTruncation
import Mathlib.Tactic.FieldSimp

namespace JSP000299
open Certificates

private theorem row_expanded_threshold_sum (rows : List (ℕ×ℝ)) :
    (rows.flatMap fun r => List.replicate r.1 r.2).sum =
      (rows.map fun r => (r.1:ℝ)*r.2).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.sum_append,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,ih]

private theorem row_expanded_mass_sum (F : ℝ→ℝ) (a : ℝ) (rows : List (ℕ×ℝ)) :
    ((rows.flatMap fun r => List.replicate r.1 r.2).map (aperyMass F a)).sum =
      (rows.map fun r => (r.1:ℝ)*aperyMass F a r.2).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul,List.map_cons,List.sum_cons,ih]

/-- A genuine finite-arity threshold row in any real profile units.
Its integer coefficient list may have any length, and decisions on the
weighted budget are made only after the source is translated to this row. -/
theorem real_apery_row_bound (F : ℝ→ℝ) {N a : ℝ} (ha : TrueAperyModulus F N a)
    (rows : List (ℕ×ℝ)) (hzero : ∀ r∈rows, 0≤r.2)
    (hbud : (rows.map fun r => (r.1:ℝ)*r.2).sum ≤ N+a) :
    (rows.map fun r => (r.1:ℝ)*aperyMass F a r.2).sum ≤ a := by
  have h := ha.targetWindow (rows.flatMap fun r => List.replicate r.1 r.2) (by
    intro t ht
    obtain ⟨r,hr,htr⟩ := List.mem_flatMap.mp ht
    rw [List.eq_of_mem_replicate htr]
    exact hzero r hr) (by rwa [row_expanded_threshold_sum])
  rwa [row_expanded_mass_sum] at h

/-- Algebraic closeout for the balanced truncated bound at any physical
cutoff and target. The normalized mass budget is one. -/
theorem balanced_budget_le_one (F : ℝ→ℝ) (N a C : ℝ) (T L : ℕ)
    (hT : 2≤T) (hL : 1≤L)
    (ha : TrueAperyModulus F N a) (hz : ∀ t≤a, F t=0)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hLo : (L:ℝ)*a≤C) (hHi : C≤((L:ℝ)+1)*a)
    (hphysical : (T:ℝ)*C/2≤N)
    (hsize : (L:ℝ)*a≤(T:ℝ))
    (hbudget : C*(T:ℝ)+(L:ℝ)*a≤(T:ℝ)+N+(((T*(L-1)/2:ℕ):ℝ)+1)*a) :
    F C≤1 := by
  let J := T*(L-1)/2
  let z := C-(N+((J:ℝ)+1)*a)/(T:ℝ)
  have hpos : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have H := balanced_truncated_prefix_bound F N a C T L hT hL ha hz hu hLo hHi hphysical
  change F C≤(L:ℝ)*a/(T:ℝ)+max 0 z at H
  by_cases h : z≤0
  · rw [max_eq_left h,add_zero] at H
    exact H.trans ((div_le_iff₀ hpos).2 (by simpa only [one_mul] using hsize))
  · rw [max_eq_right (le_of_not_ge h)] at H
    apply H.trans
    dsimp only [z]
    have he : (L:ℝ)*a/(T:ℝ)+(C-(N+((J:ℝ)+1)*a)/(T:ℝ)) =
        ((L:ℝ)*a+C*(T:ℝ)-(N+((J:ℝ)+1)*a))/(T:ℝ) := by field_simp; ring
    rw [he]
    apply (div_le_iff₀ hpos).2
    change (L:ℝ)*a+C*(T:ℝ)-(N+((J:ℝ)+1)*a)≤1*(T:ℝ)
    linarith only [hbudget]

end JSP000299
