import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace JSP000299

private def revLayer (L i : ℕ) : ℕ := L-1-i
private def rotLayer (L i : ℕ) : ℕ :=
  if i < (L+1)/2 then i+L/2 else i-(L+1)/2
private def zigLayer (L i : ℕ) : ℕ :=
  if i < (L+1)/2 then 2*((L+1)/2-1-i) else 2*(L-1-i)+1

private theorem revLayer_lt {L i : ℕ} (hi : i < L) : revLayer L i < L := by
  unfold revLayer
  omega

private theorem rotLayer_lt {L i : ℕ} (hi : i < L) : rotLayer L i < L := by
  unfold rotLayer
  split <;> omega

private theorem zigLayer_lt {L i : ℕ} (hi : i < L) : zigLayer L i < L := by
  unfold zigLayer
  split <;> omega

private theorem triple_budget {L i : ℕ} (hi : i < L) :
    3*(L-1)/2 ≤ i + rotLayer L i + zigLayer L i := by
  unfold rotLayer zigLayer
  by_cases h : i < (L+1)/2 <;> simp only [h, if_true, if_false] <;> omega

private theorem sum_range_perm (L : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < L, p i < L)
    (hinj : ∀ i < L, ∀ j < L, p i = p j → i = j) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range L, f (p i)) = ∑ i ∈ Finset.range L, f i := by
  have hsub : (Finset.range L).image p ⊆ Finset.range L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hp i (Finset.mem_range.mp hi))
  have hi : Set.InjOn p (↑(Finset.range L) : Set ℕ) :=
    fun i hi j hj he => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) he
  have he : (Finset.range L).image p = Finset.range L :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hi).ge
  have hs := Finset.sum_image (s := Finset.range L) (g := p) (f := f)
    (fun i hi' j hj' he' => hi hi' hj' he')
  rwa [he, eq_comm] at hs

private theorem sum_rev (L : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range L, f (revLayer L i)) = ∑ i ∈ Finset.range L, f i := by
  apply sum_range_perm L _ (fun _ => revLayer_lt) _ f
  intro i hi j hj he
  unfold revLayer at he
  omega

private theorem sum_rot (L : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range L, f (rotLayer L i)) = ∑ i ∈ Finset.range L, f i := by
  apply sum_range_perm L _ (fun _ => rotLayer_lt) _ f
  intro i hi j hj he
  unfold rotLayer at he
  by_cases hic : i < (L+1)/2 <;> by_cases hjc : j < (L+1)/2 <;>
    simp only [hic, hjc, if_true, if_false] at he <;> omega

private theorem sum_zig (L : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range L, f (zigLayer L i)) = ∑ i ∈ Finset.range L, f i := by
  apply sum_range_perm L _ (fun _ => zigLayer_lt) _ f
  intro i hi j hj he
  unfold zigLayer at he
  by_cases hic : i < (L+1)/2 <;> by_cases hjc : j < (L+1)/2 <;>
    simp only [hic, hjc, if_true, if_false] at he <;> omega

private def pairs (L k i : ℕ) : List ℕ :=
  List.replicate k i ++ List.replicate k (revLayer L i)

private theorem pairs_length (L k i : ℕ) : (pairs L k i).length = 2*k := by
  simp [pairs]
  omega

private theorem pairs_mem_lt {L k i j : ℕ} (hi : i < L) (hj : j ∈ pairs L k i) : j < L := by
  unfold pairs at hj
  rcases List.mem_append.mp hj with h | h
  · rw [List.eq_of_mem_replicate h]; exact hi
  · rw [List.eq_of_mem_replicate h]; exact revLayer_lt hi

private theorem pairs_index_sum {L k i : ℕ} (hi : i < L) : (pairs L k i).sum = k*(L-1) := by
  rw [pairs, List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat, ← Nat.mul_add]
  congr
  unfold revLayer
  omega

private theorem pairs_real_sum (L k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range L, ((pairs L k i).map f).sum) =
      (2*(k : ℝ)) * ∑ i ∈ Finset.range L, f i := by
  simp only [pairs, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rev]
  ring

/-- A finite uniform-marginal coupling of T layers. Every row has index sum
at least floor(T(L-1)/2), so each row can meet the same truncated budget.
Even T uses complementary pairs; odd T uses one explicit permutation triple.
The last equation is an exact finite average, for any real layer values. -/
theorem exists_balanced_layer_rows (L T : ℕ) (hT : 2 ≤ T) :
    ∃ rows : ℕ → List ℕ,
      (∀ i < L, (rows i).length = T ∧
        (∀ j ∈ rows i, j < L) ∧ T*(L-1)/2 ≤ (rows i).sum) ∧
      (∀ f : ℕ → ℝ, (∑ i ∈ Finset.range L, ((rows i).map f).sum) =
        (T : ℝ) * ∑ i ∈ Finset.range L, f i) := by
  by_cases hpar : T % 2 = 0
  · let k := T/2
    have he : T = 2*k := by dsimp [k]; omega
    refine ⟨pairs L k, ?_, ?_⟩
    · intro i hi
      refine ⟨(pairs_length L k i).trans he.symm, fun j hj => pairs_mem_lt hi hj, ?_⟩
      rw [pairs_index_sum hi, he]
      have hh : (2*k)*(L-1) = (k*(L-1))*2 := by ring
      rw [hh, Nat.mul_div_cancel _ (by decide)]
    · intro f
      rw [pairs_real_sum, he]
      push_cast
      ring
  · let k := (T-3)/2
    have he : T = 2*k+3 := by dsimp [k]; omega
    let rows (i : ℕ) := [i, rotLayer L i, zigLayer L i] ++ pairs L k i
    refine ⟨rows, ?_, ?_⟩
    · intro i hi
      refine ⟨?_, ?_, ?_⟩
      · simp only [rows, List.length_append, List.length_cons, List.length_nil, pairs_length]
        omega
      · intro j hj
        rcases List.mem_append.mp hj with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact hi
          · exact rotLayer_lt hi
          · exact zigLayer_lt hi
        · exact pairs_mem_lt hi h
      · have htr := triple_budget hi
        simp only [rows, List.sum_append, List.sum_cons, List.sum_nil, add_zero, pairs_index_sum hi]
        rw [he, show (2*k+3)*(L-1) = 3*(L-1) + (k*(L-1))*2 by ring,
          Nat.add_mul_div_right _ _ (by decide)]
        omega
    · intro f
      simp only [rows, List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, Finset.sum_add_distrib, sum_rot, sum_zig]
      rw [pairs_real_sum, he]
      push_cast
      ring

end JSP000299
