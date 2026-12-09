import JSP000299.Certificates.QuarterActualProfile
import JSP000299.Certificates.ActualPhaseLadder
import Mathlib.Tactic

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def sixEarlyThreshold (A : ℝ) : ℝ := C₀-5*A
noncomputable def sixMassFloor (A : ℝ) : ℝ := 1-10*A/7
noncomputable def sixSpanUpper (A : ℝ) (g j : ℕ) : ℝ :=
  min (C₀-6*A) ((N₀-(j:ℝ)*A-2*(g:ℝ)*sixMassFloor A)/((j:ℝ)-2))

/-- The actual earliest prefix in the exceptional six-layer interval is
strictly denser than one third of its available span. -/
theorem sixLayer_early_mass {F : ℝ→ℝ} {A : ℝ}
    (hLo : 2/3≤A) (hHi : A≤37/54) (hmod : TrueAperyModulus F N₀ A)
    (hExcess : 1<F C₀) : sixMassFloor A < F (sixEarlyThreshold A) := by
  let x (i : ℕ) := aperyMass F A (C₀-(i:ℝ)*A)
  have row (I : List ℕ) (hn : ∀ i∈I,0≤C₀-(i:ℝ)*A)
      (hb : (I.map (fun (i : ℕ) => C₀-(i:ℝ)*A)).sum≤N₀+A) : (I.map x).sum≤A := by
    have H := hmod.targetWindow (I.map (fun (i : ℕ) => C₀-(i:ℝ)*A))
      (fun t ht => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht; exact hn _ hi) hb
    simpa only [x,List.map_map,Function.comp_def] using H
  have P := row [0,0,4]
    (by norm_num [List.forall_mem_cons]; linarith only [hHi])
    (by norm_num [List.sum_cons]; linarith only [hLo])
  have Q := row [0,1,3]
    (by norm_num [List.forall_mem_cons]; constructor <;> linarith only [hHi])
    (by norm_num [List.sum_cons]; linarith only [hLo])
  have R := row [1,1,2]
    (by norm_num [List.forall_mem_cons]; constructor <;> linarith only [hHi])
    (by norm_num [List.sum_cons]; linarith only [hLo])
  have U := row [1,1,4,4]
    (by norm_num [List.forall_mem_cons]; constructor <;> linarith only [hHi])
    (by norm_num [List.sum_cons]; linarith only [hLo])
  have V := row [2,2,3,3]
    (by norm_num [List.forall_mem_cons]; constructor <;> linarith only [hHi])
    (by norm_num [List.sum_cons]; linarith only [hLo])
  have H := apery_ladder_sum F A C₀ 5
  change (∑ i∈Finset.range 5,x i)=_ at H
  norm_num only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at P Q R U V
  norm_num [Finset.sum_range_succ] at H
  unfold sixEarlyThreshold sixMassFloor
  linarith only [P,Q,R,U,V,H,hExcess,hHi]

/-- Arithmetic orientation of the true Lev folds. Once the finite
parameters have been made constant, only two rank-one congruence cases
can remain; this theorem proves the uniform span bounds for both. -/
theorem sixLayer_orientation {A M w : ℝ} {g κ : ℕ}
    (hLo : 2/3≤A) (hHi : A≤37/54) (hW : sixMassFloor A<w)
    (hSpan : M-A≤C₀-6*A) (hRank : (g:ℝ)*(κ:ℝ)*w≤M-A)
    (hg : 0<g) (hk : 0<κ) (odd : Bool)
    (avoid : ∀ j : ℕ, 2*κ≤j → (g=1 ∨ odd=false ∨ j%2=0) →
      N₀≤(j:ℝ)*A+(κ:ℝ)*(2*(M-A)-((κ:ℝ)+1)*(g:ℝ)*w) ∨
      (j:ℝ)*M-(κ:ℝ)*(2*(M-A)-((κ:ℝ)+1)*(g:ℝ)*w)≤N₀) :
    κ=1 ∧
      ((g=1 ∧ M-A≤sixSpanUpper A 1 13) ∨
       (g=2 ∧ odd=true ∧ A≤133/198 ∧ M-A≤sixSpanUpper A 2 12)) := by
  have hp : 0<sixMassFloor A := by unfold sixMassFloor; linarith only [hHi]
  have hw : 0<w := hp.trans hW
  have hSmall : M-A<3*w := by unfold sixMassFloor at hW; linarith only [hSpan,hW,hLo]
  have hab : g*κ<3 := by
    by_contra! h
    have h' : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast h
    linarith only [hSmall,hRank,mul_le_mul_of_nonneg_right h' hw.le]
  have hg₂ : g≤2 := by have H := Nat.le_mul_of_pos_right g hk; omega
  have hk₂ : κ≤2 := by have H := Nat.le_mul_of_pos_left κ hg; omega
  interval_cases g <;> interval_cases κ
  · refine ⟨rfl,Or.inl ⟨rfl,?_⟩⟩
    have h13 := avoid 13 (by decide) (Or.inl rfl)
    norm_num at h13 hRank
    have hr : 11*M+2*A+2*w≤N₀ := by
      rcases h13 with h|h
      · unfold sixMassFloor at hW
        exfalso; linarith only [h,hSpan,hW,hLo,hHi]
      · linarith only [h]
    unfold sixSpanUpper
    apply le_min hSpan
    norm_num
    unfold sixMassFloor at hW ⊢
    linarith only [hr,hW]
  · exfalso
    have H := avoid 13 (by decide) (Or.inl rfl)
    norm_num at H hRank
    unfold sixMassFloor at hW
    rcases H with H|H <;> linarith only [H,hSpan,hRank,hW,hLo,hHi]
  · cases odd
    · exfalso
      have H := avoid 13 (by decide) (Or.inr (Or.inl rfl))
      norm_num at H hRank
      unfold sixMassFloor at hW
      rcases H with H|H <;> linarith only [H,hSpan,hRank,hW,hLo,hHi]
    · refine ⟨rfl,Or.inr ⟨rfl,rfl,?_,?_⟩⟩
      · norm_num at hRank
        unfold sixMassFloor at hW
        linarith only [hRank,hSpan,hW]
      · have H := avoid 12 (by decide) (Or.inr (Or.inr (by decide)))
        norm_num at H hRank
        unfold sixSpanUpper
        apply le_min hSpan
        norm_num
        unfold sixMassFloor at hW ⊢
        rcases H with H|H
        · exfalso; linarith only [H,hSpan,hW,hLo,hHi]
        · linarith only [H,hW]
  · norm_num at hab

#print axioms sixLayer_early_mass
#print axioms sixLayer_orientation

end JSP000299.Certificates
