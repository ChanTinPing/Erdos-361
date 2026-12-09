import JSP000299.Certificates.SixPhaseHoles
import JSP000299.ParityExclusionCapacity

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

inductive SixPhaseRow (n Q : ℕ) where
  | basic (r : PhysicalPhaseRow n Q)
  | early (i : Fin n)
  | reduced (u d K : ℕ) (bound : u+d+Q*(K-1)<n) (m : ℕ) (holes : Fin m→SixPhaseHole)

namespace SixPhaseRow

variable {n Q : ℕ}

def terms (row : SixPhaseRow n Q) : SparseTerms n :=
  match row with
  | .basic r => r.terms
  | .early i => [(i,1)]
  | .reduced u d K hb _ _ => (PhysicalPhaseRow.phase u d K hb : PhysicalPhaseRow n Q).terms

def slopeQ (row : SixPhaseRow n Q) : ℚ :=
  match row with
  | .basic r => r.slopeQ
  | .early _ => 0
  | .reduced _ d _ _ _ _ => -(d:ℚ)/(Q:ℚ)

def rhs (g : ℕ) (lo hi : ℚ) (row : SixPhaseRow n Q) : ℚ :=
  match row with
  | .basic r => r.rhs
  | .early _ => SixPhaseHole.earlyBoundQ g lo hi
  | .reduced _ _ _ _ _ holes => -(∑ i, ((holes i).right-(holes i).left))/2

def Valid (g : ℕ) (lo hi : ℚ) (row : SixPhaseRow n Q) : Prop :=
  match row with
  | .basic r => r.Valid lo hi
  | .early i => i.val=5*Q
  | .reduced u d _ _ _ holes =>
      (∀ i, (holes i).Valid g Q u d lo hi) ∧
      (∀ i j, i≠j→(holes i).parity=(holes j).parity→
        (holes i).right≤(holes j).left ∨ (holes j).right≤(holes i).left)

instance (g : ℕ) (lo hi : ℚ) (r : SixPhaseRow n Q) : Decidable (r.Valid g lo hi) := by
  cases r <;> unfold Valid <;> infer_instance

private theorem value_append (l r : SparseTerms n) (x : Fin n→ℝ) :
    SparseTerms.value x (l++r)=SparseTerms.value x l+SparseTerms.value x r := by
  induction l with
  | nil => simp [SparseTerms.value]
  | cons a l ih =>
    rcases a with ⟨i,c⟩
    simp [SparseTerms.value,ih,add_assoc]

private theorem value_flatMap {ι : Type*} (l : List ι) (p : ι→SparseTerms n) (x : Fin n→ℝ) :
    SparseTerms.value x (l.flatMap p)=(l.map (fun i => SparseTerms.value x (p i))).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.flatMap_cons,value_append,ih]

private theorem phase_row_value {u d K : ℕ} (hb : u+d+Q*(K-1)<n) (z : ℕ→ℝ) :
    SparseTerms.value (z ∘ Fin.val) ((PhysicalPhaseRow.phase u d K hb : PhysicalPhaseRow n Q).terms) =
    ∑ j∈Finset.range K, (z (u+Q*j)-z ((u+d)+Q*j)) := by
  simp only [PhysicalPhaseRow.terms,value_flatMap,SparseTerms.value,Function.comp_def,Rat.cast_one,Rat.cast_neg,
    one_mul,neg_one_mul,add_zero,←sub_eq_add_neg]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j => z (u+Q*j)-z ((u+d)+Q*j)) K

theorem real_valid
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ} {g : ℕ} {lo hi : ℚ}
    (ρ : SixPhaseRow n Q) (v : ρ.Valid g lo hi)
    (hlo : (lo:ℝ)≤A) (hhi : A≤(hi:ℝ)) (hQ : 0<Q) (hA : 0≤A)
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A g)
    (hP : TruePhaseProfile N₀ C₀ A Q (aperyMass F A ∘ phaseTime C₀ A Q))
    (hT : ∀ i : Fin n,A≤phaseTime C₀ A Q i.val) (hMono : Monotone (aperyMass F A)) (hzero : F (C₀-6*A)=0) :
    SparseTerms.value ((aperyMass F A ∘ phaseTime C₀ A Q) ∘ Fin.val) ρ.terms+
      (ρ.slopeQ:ℝ)*A≤(ρ.rhs g lo hi:ℝ) := by
  let z := aperyMass F A ∘ phaseTime C₀ A Q
  cases ρ with
  | basic ρ => exact ρ.real_valid v hlo hhi hP hT hA
  | early i =>
    have H : i.val=5*Q := v
    have hi : phaseTime C₀ A Q i.val=sixEarlyThreshold A := by
      rw [H,mul_comm]
      have h := phaseTime_add C₀ A hQ 0 5
      simpa [sixEarlyThreshold,phaseTime] using h
    have he : aperyMass F A (sixEarlyThreshold A)=F (sixEarlyThreshold A) := by
      unfold aperyMass
      rw [show sixEarlyThreshold A-A=C₀-6*A by unfold sixEarlyThreshold; ring,hzero,sub_zero]
    have h := src.early.trans (SixPhaseHole.early_bound_cast (g:=g) hlo hhi)
    simpa only [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,hi,he,
      Rat.cast_one,Rat.cast_zero,one_mul,add_zero,zero_mul] using h
  | reduced u d K hb m holes =>
    let U := phaseTime C₀ A Q u
    let L := phaseTime C₀ A Q (u+d)
    have hT' : u+d<n := lt_of_le_of_lt (Nat.le_add_right _ _) hb
    have hL : 0≤L := hA.trans (hT ⟨u+d,hT'⟩)
    have hLE : L≤U := sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right u d) hA)
        (Nat.cast_nonneg Q)) _
    have hS (i : Fin m) := SixPhaseHole.realBounds (v.1 i) hlo hhi
    have hH := JSP000299.realized_parity_exclusion_capacity p (Finset.univ : Finset (Fin m))
      (fun i => ((holes i).left:ℝ)) (fun i => ((holes i).right:ℝ)) (fun i => (holes i).parity)
      hL hLE
      (fun i _ => ⟨(hS i).1,by exact_mod_cast (v.1 i).2.2.2.2.2.1,(hS i).2.1,(v.1 i).2.2.1⟩)
      (fun i _ j _ hne hp => (v.2 i j hne hp).elim
        (fun h => Or.inl (by exact_mod_cast h)) (fun h => Or.inr (by exact_mod_cast h)))
      (fun i _ ε he => SixPhaseHole.eventual_forbidden p src (v.1 i) hlo hhi ε he)
    have hAlg := apery_aligned_difference_le_physical
      (realized_standard_prefix_bounds p).1
      hMono
      hLE (Finset.range K) K (fun _ hi => hi)
    have H : (∑ j∈Finset.range K,(z (u+Q*j)-z ((u+d)+Q*j)))≤F U-F L := by
      simpa only [z,Function.comp_def,phaseTime_add C₀ A hQ,U,L] using hAlg
    change SparseTerms.value (z ∘ Fin.val) ((PhysicalPhaseRow.phase u d K hb : PhysicalPhaseRow n Q).terms)+_≤_
    rw [phase_row_value]
    norm_num [slopeQ,rhs,Rat.cast_neg,Rat.cast_div,Rat.cast_sub,Rat.cast_sum]
    have he : U-L=(d:ℝ)*A/(Q:ℝ) := by
      unfold U L phaseTime
      push_cast
      ring
    have hcoef : -(d:ℝ)/(Q:ℝ)*A=-((d:ℝ)*A/(Q:ℝ)) := by ring
    rw [hcoef]
    rw [Finset.sum_sub_distrib] at hH H
    linarith only [hH,H,he]

end SixPhaseRow
end JSP000299.Certificates
