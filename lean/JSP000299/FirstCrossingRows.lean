import JSP000299.RealAperyRows
import JSP000299.SmallCapSingleLayer

namespace JSP000299
open Certificates

noncomputable def firstCrossC : ℝ := 79/14

private theorem firstCrossRow2 (F : ℝ→ℝ) (a : ℝ) (ha : TrueAperyModulus F 20 a)
    (u v : ℕ) (haC : a≤firstCrossC)
    (h : (u:ℝ)*firstCrossC+(v:ℝ)*(firstCrossC-a)≤20+a) :
    (u:ℝ)*aperyMass F a firstCrossC+(v:ℝ)*aperyMass F a (firstCrossC-a)≤a := by
  have H := real_apery_row_bound F ha [(u,firstCrossC),(v,firstCrossC-a)] (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h <;> subst r
    · norm_num [firstCrossC]
    · exact sub_nonneg.mpr haC)
    (by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h)
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using H

private theorem firstCrossRow3 (F : ℝ→ℝ) (a : ℝ) (ha : TrueAperyModulus F 20 a)
    (u v w : ℕ) (haC : 2*a≤firstCrossC)
    (h : (u:ℝ)*firstCrossC+(v:ℝ)*(firstCrossC-a)+(w:ℝ)*(firstCrossC-2*a)≤20+a) :
    (u:ℝ)*aperyMass F a firstCrossC+(v:ℝ)*aperyMass F a (firstCrossC-a)+
      (w:ℝ)*aperyMass F a (firstCrossC-2*a)≤a := by
  have H := real_apery_row_bound F ha [(u,firstCrossC),(v,firstCrossC-a),(w,firstCrossC-2*a)] (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h <;> subst r
    · norm_num [firstCrossC]
    · exact sub_nonneg.mpr (by have := ha.positive; linarith)
    · exact sub_nonneg.mpr haC)
    (by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h)
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using H

private theorem firstCrossRow4 (F : ℝ→ℝ) (a : ℝ) (ha : TrueAperyModulus F 20 a)
    (u v w z : ℕ) (haC : 3*a≤firstCrossC)
    (h : (u:ℝ)*firstCrossC+(v:ℝ)*(firstCrossC-a)+(w:ℝ)*(firstCrossC-2*a)+
      (z:ℝ)*(firstCrossC-3*a)≤20+a) :
    (u:ℝ)*aperyMass F a firstCrossC+(v:ℝ)*aperyMass F a (firstCrossC-a)+
      (w:ℝ)*aperyMass F a (firstCrossC-2*a)+(z:ℝ)*aperyMass F a (firstCrossC-3*a)≤a := by
  have H := real_apery_row_bound F ha [(u,firstCrossC),(v,firstCrossC-a),(w,firstCrossC-2*a),(z,firstCrossC-3*a)]
    (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with h|h|h|h <;> subst r
      · norm_num [firstCrossC]
      · exact sub_nonneg.mpr (by have := ha.positive; linarith)
      · exact sub_nonneg.mpr (by have := ha.positive; linarith)
      · exact sub_nonneg.mpr haC)
    (by simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h)
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using H

private theorem firstCrossing_balance_low (F : ℝ→ℝ) (a : ℝ) (L : ℕ)
    (hL : L=3 ∨ L=4 ∨ L=5) (ha : TrueAperyModulus F 20 a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤5) (hhi : firstCrossC≤((L:ℝ)+1)*a) :
    F firstCrossC≤1 := by
  apply balanced_budget_le_one F 20 a firstCrossC 5 L (by decide) (by omega) ha hz hu
    (hlo.trans (by norm_num [firstCrossC])) hhi (by norm_num [firstCrossC]) hlo
  rcases hL with h|h|h <;> subst L <;> norm_num [firstCrossC] at * <;> linarith only [hhi]

private theorem firstCrossing_balance_six (F : ℝ→ℝ) (a : ℝ) (L : ℕ)
    (hL : 6≤L ∨ (L=5 ∧ 55/56≤a) ∨ (L=4 ∧ 55/42≤a))
    (ha : TrueAperyModulus F 20 a) (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤firstCrossC) (hhi : firstCrossC≤((L:ℝ)+1)*a) :
    F firstCrossC≤1 := by
  apply balanced_budget_le_one F 20 a firstCrossC 6 L (by decide) (by omega) ha hz hu
    hlo hhi (by norm_num [firstCrossC]) (hlo.trans (by norm_num [firstCrossC]))
  rcases hL with h|⟨h,hA⟩|⟨h,hA⟩
  · have ht : 6*(L-1)/2=3*(L-1) := by omega
    have huL : 1≤L := by omega
    rw [ht,Nat.cast_mul,Nat.cast_sub huL,Nat.cast_one,Nat.cast_ofNat]
    have HL : 5*((L:ℝ)+1)≤7*((L:ℝ)-1) := by
      have H : 5*(L+1)≤7*(L-1) := by omega
      have H' : (5:ℝ)*((L:ℝ)+1)≤(7:ℝ)*(((L-1:ℕ):ℝ)) := by exact_mod_cast H
      rwa [Nat.cast_sub huL,Nat.cast_one] at H'
    have HH := mul_le_mul_of_nonneg_right HL ha.positive.le
    norm_num [firstCrossC] at *
    nlinarith only [HH,hhi]
  · subst L
    norm_num [firstCrossC] at *
    linarith
  · subst L
    norm_num [firstCrossC] at *
    linarith

/-- All ordinary windows with three or more early layers at the first
nonreciprocal crossing, closing both small weighted-row gaps. -/
theorem firstCrossing_manyLayers (F : ℝ→ℝ) (a : ℝ) (L : ℕ) (hL : 3≤L)
    (ha : TrueAperyModulus F 20 a) (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤firstCrossC) (hhi : firstCrossC≤((L:ℝ)+1)*a) :
    F firstCrossC≤1 := by
  by_cases h₆ : 6≤L
  · exact firstCrossing_balance_six F a L (Or.inl h₆) ha hz hu hlo hhi
  rcases (show L=3 ∨ L=4 ∨ L=5 by omega) with h|h|h
  · subst L
    norm_num only [Nat.cast_ofNat] at hlo hhi
    by_cases h : a≤5/3
    · exact firstCrossing_balance_low F a 3 (Or.inl rfl) ha hz hu (by norm_num; linarith) (by norm_num; exact hhi)
    let C := firstCrossC
    let X := aperyMass F a C
    let Y := aperyMass F a (C-a)
    let Z := aperyMass F a (C-2*a)
    have hP : F C=X+Y+Z := by
      dsimp [X,Y,Z,aperyMass]
      rw [show C-2*a=C-a-a by ring,hz (C-a-a-a) (by linarith)]
      ring
    have haC : 2*a≤C := by have := ha.positive; linarith
    have row (r s t : ℕ) (H : (r:ℝ)*C+(s:ℝ)*(C-a)+(t:ℝ)*(C-2*a)≤20+a) :
        (r:ℝ)*X+(s:ℝ)*Y+(t:ℝ)*Z≤a :=
      firstCrossRow3 F a ha r s t haC H
    change F C≤1
    rw [hP]
    have hC : C=79/14 := rfl
    by_cases h₁ : a≤9/5
    · have H₁ := row 1 1 5 (by norm_num; linarith)
      have H₂ := row 2 2 1 (by norm_num; linarith)
      norm_num at H₁ H₂
      linarith only [H₁,H₂,h₁]
    by_cases h₂ : a≤715/392
    · have H₁ := row 1 1 6 (by norm_num; linarith)
      have H₂ := row 1 4 0 (by norm_num; linarith)
      have H₃ := row 3 0 2 (by norm_num; linarith)
      norm_num at H₁ H₂ H₃
      linarith only [H₁,H₂,H₃,h₂]
    · have H₁ := row 1 4 0 (by norm_num; linarith)
      have H₂ := row 3 1 0 (by norm_num; linarith)
      norm_num at H₁ H₂
      have H₃ := hu a (C-2*a) (by linarith)
      have hZ : Z=F (C-2*a) := by
        unfold Z aperyMass
        rw [hz (C-2*a-a) (by linarith),sub_zero]
      rw [hz a le_rfl,sub_zero,←hZ] at H₃
      linarith only [H₁,H₂,H₃,hC,h₂]
  · subst L
    norm_num only [Nat.cast_ofNat] at hlo hhi
    by_cases h : a≤5/4
    · exact firstCrossing_balance_low F a 4 (Or.inr (Or.inl rfl)) ha hz hu (by norm_num; linarith) (by norm_num; exact hhi)
    by_cases h₁ : 55/42≤a
    · exact firstCrossing_balance_six F a 4 (Or.inr (Or.inr ⟨rfl,h₁⟩)) ha hz hu (by norm_num; exact hlo) (by norm_num; exact hhi)
    let C := firstCrossC
    let X := aperyMass F a C
    let Y := aperyMass F a (C-a)
    let Z := aperyMass F a (C-2*a)
    let W := aperyMass F a (C-3*a)
    have hP : F C=X+Y+Z+W := by
      dsimp [X,Y,Z,W,aperyMass]
      rw [show C-2*a=C-a-a by ring,show C-3*a=C-a-a-a by ring,hz (C-a-a-a-a) (by linarith)]
      ring
    have haC : 3*a≤C := by have := ha.positive; linarith
    have row (r s t z : ℕ)
        (H : (r:ℝ)*C+(s:ℝ)*(C-a)+(t:ℝ)*(C-2*a)+(z:ℝ)*(C-3*a)≤20+a) :
        (r:ℝ)*X+(s:ℝ)*Y+(t:ℝ)*Z+(z:ℝ)*W≤a :=
      firstCrossRow4 F a ha r s t z haC H
    have hC : C=79/14 := rfl
    have H₁ := row 1 1 1 4 (by norm_num; linarith)
    have H₂ := row 1 2 2 0 (by norm_num; linarith)
    have H₃ := row 2 1 1 1 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃
    change F C≤1
    rw [hP]
    linarith only [H₁,H₂,H₃,h₁]
  · subst L
    norm_num only [Nat.cast_ofNat] at hlo hhi
    by_cases h : a≤1
    · exact firstCrossing_balance_low F a 5 (Or.inr (Or.inr rfl)) ha hz hu (by norm_num; linarith) (by norm_num; exact hhi)
    · exact firstCrossing_balance_six F a 5 (Or.inr (Or.inl ⟨rfl,by linarith⟩)) ha hz hu (by norm_num; exact hlo) (by norm_num; exact hhi)

/-- True two-layer row closures below the hard 7/3 threshold, the mass
lower bound in the hard band, and the high-β single-row bound. -/
theorem firstCrossing_twoLayer_rows (F : ℝ→ℝ) (a : ℝ) (ha : TrueAperyModulus F 20 a)
    (hz : ∀ t≤a, F t=0) (hlo : 2*a≤firstCrossC) (hhi : firstCrossC≤3*a) :
    (a≤7/3 → F firstCrossC≤1) ∧
    (7/3≤a → F firstCrossC≤a/3+2*F (firstCrossC-a)/3) ∧
    (18/7≤a → F firstCrossC≤a/4+F (firstCrossC-a)) := by
  let C := firstCrossC
  let X := aperyMass F a C
  let Y := F (C-a)
  have hY : aperyMass F a (C-a)=Y := by rw [aperyMass,hz (C-a-a) (by linarith),sub_zero]
  have hP : F C=X+Y := by simp only [X,Y,aperyMass,sub_add_cancel]
  have row (u v : ℕ) (H : (u:ℝ)*C+(v:ℝ)*(C-a)≤20+a) :
    (u:ℝ)*X+(v:ℝ)*Y≤a := by
    have R := firstCrossRow2 F a ha u v (by have := ha.positive; linarith) H
    change (u:ℝ)*X+(v:ℝ)*aperyMass F a (C-a)≤a at R
    rwa [hY] at R
  have hC : C=79/14 := rfl
  change (a≤7/3 → F C≤1) ∧ (7/3≤a → F C≤a/3+2*Y/3) ∧ (18/7≤a → F C≤a/4+Y)
  rw [hP]
  refine ⟨?_,?_,?_⟩
  · intro hl
    by_cases ha' : a≤11/5
    · have R₁ := row 1 4 (by norm_num; linarith)
      have R₂ := row 3 1 (by norm_num; linarith)
      norm_num at R₁ R₂
      linarith only [R₁,R₂,ha']
    · have R₁ := row 2 3 (by norm_num; linarith)
      have R₂ := row 3 1 (by norm_num; linarith)
      norm_num at R₁ R₂
      linarith only [R₁,R₂,hl]
  · intro hl
    have H := row 3 1 (by norm_num; linarith)
    norm_num at H
    linarith
  · intro hl
    have H := row 4 0 (by norm_num; linarith)
    norm_num at H
    linarith

end JSP000299
