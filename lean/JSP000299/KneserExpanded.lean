import JSP000299.KneserCount

open scoped Pointwise

namespace JSP000299
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem rowSum_map_add_idempotent (sets : List (Finset G)) (H : Finset G)
    (hH : H + H = H) (hsets : sets ≠ []) :
    rowSum (sets.map (fun s => s + H)) = rowSum sets + H := by
  induction sets with
  | nil => exact (hsets rfl).elim
  | cons s ss ih =>
      cases ss with
      | nil =>
          change (s + H) + ({0} : Finset G) = (s + ({0} : Finset G)) + H
          simp [Finset.singleton_zero]
      | cons t ts =>
          change (s + H) + rowSum ((t :: ts).map (fun v => v + H)) =
            (s + rowSum (t :: ts)) + H
          rw [ih (by simp)]
          calc
            (s + H) + (rowSum (t :: ts) + H) = (s + rowSum (t :: ts)) + (H + H) := by ac_rfl
            _ = (s + rowSum (t :: ts)) + H := by rw [hH]

/-- Iterated Kneser in its stronger, expanded-fibre form. In contrast to the
ordinary row bound, each summand counts all of its occupied stabilizer cosets. -/
theorem row_expanded_card_sum_le (sets : List (Finset G))
    (hzero : ∀ s ∈ sets, (0 : G) ∈ s) (hsets : sets ≠ []) :
    (sets.map (fun s => (s + (rowSum sets).addStab).card)).sum ≤
      (rowSum sets).card + (sets.length - 1) * (rowSum sets).addStab.card := by
  let U := rowSum sets
  let H := U.addStab
  let expanded := sets.map (fun s => s + H)
  have hU0 : (0 : G) ∈ U := zero_mem_rowSum sets hzero
  have hH0 : (0 : G) ∈ H := (show U.Nonempty from ⟨0, hU0⟩).zero_mem_addStab
  have hH : H + H = H := Finset.addStab_add_addStab U
  have hsum : rowSum expanded = U := by
    rw [show rowSum expanded = rowSum sets + H from rowSum_map_add_idempotent sets H hH hsets]
    exact Finset.add_addStab U
  have hzero' : ∀ s ∈ expanded, (0 : G) ∈ s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact Finset.mem_add.mpr ⟨0, hzero t ht, 0, hH0, zero_add 0⟩
  have hcard := row_card_sum_le expanded hzero'
  have hlen : expanded.length = sets.length := by simp [expanded]
  rw [hsum, hlen] at hcard
  simpa only [expanded, List.map_map, Function.comp_def, U, H] using hcard

end JSP000299
