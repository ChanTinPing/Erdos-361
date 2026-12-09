import JSP000299.Certificates.CentralRealization
import Mathlib.Tactic

set_option linter.unnecessarySeqFocus false

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- Four-layer early mass: a true minimum modulus and a single legal
three-element Kneser window leave the remainder in the earliest slice. -/
theorem centralEarlyMass {F : ℝ → ℝ} {A : ℝ}
    (hA : C₀/5 ≤ A) (hAhi : A ≤ 1)
    (hmod : TrueAperyModulus F N₀ A)
    (hex : 1 < F C₀) : 1-A < F (C₀-3*A) := by
  have h := hmod.targetWindow [C₀, C₀-A, C₀-2*A] (by
      norm_num [List.forall_mem_cons] <;> (repeat' constructor <;> linarith only [hAhi]))
    (by norm_num [List.sum_cons] <;> linarith only [hA])
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,aperyMass] at h
  rw [show C₀-A-A = C₀-2*A by ring, show C₀-2*A-A = C₀-3*A by ring] at h
  linarith only [h,hex]

/-- A genuine three-layer modulus in this interval would already deny positive
excess. The C−3b remainder vanishes at the known true minimum A. -/
theorem centralGapThree_of_modulus {F : ℝ → ℝ} {A b : ℝ}
    (hAhi : A ≤ 1) (hlo : (C₀-A)/3 ≤ b) (hhi : b ≤ 10/9)
    (zeroA : ∀ t ≤ A, F t=0) (hmod : TrueAperyModulus F N₀ b) : F C₀ ≤ 1 := by
  let x := aperyMass F b C₀
  let y := aperyMass F b (C₀-b)
  let z := aperyMass F b (C₀-2*b)
  have hb : 64/63 ≤ b := by linarith only [hAhi,hlo]
  have h1 : x+x+z ≤ b := by
    have h := hmod.targetWindow [C₀,C₀,C₀-2*b] (by
        norm_num [List.forall_mem_cons] <;> linarith only [hhi])
      (by norm_num [List.sum_cons] <;> linarith only [hb])
    simpa only [x,z,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,add_assoc]
      using h
  have h2 : x+y+y ≤ b := by
    have h := hmod.targetWindow [C₀,C₀-b,C₀-b] (by
        norm_num [List.forall_mem_cons] <;> linarith only [hhi])
      (by norm_num [List.sum_cons] <;> linarith only [hb])
    simpa only [x,y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,add_assoc]
      using h
  have h3 : y+y+z+z ≤ b := by
    have h := hmod.targetWindow [C₀-b,C₀-b,C₀-2*b,C₀-2*b] (by
        norm_num [List.forall_mem_cons] <;> (repeat' constructor <;> linarith only [hhi]))
      (by norm_num [List.sum_cons] <;> linarith only [hb])
    simpa only [y,z,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,add_assoc]
      using h
  have hz : F (C₀-3*b)=0 := zeroA _ (by linarith only [hlo])
  have hf : F C₀=x+y+z := by
    dsimp only [x,y,z,aperyMass]
    rw [show C₀-b-b=C₀-2*b by ring,show C₀-2*b-b=C₀-3*b by ring,hz]
    ring
  linarith only [h1,h2,h3,hf,hhi]

/-- A genuine two-layer modulus in this interval pays the entire prefix with
weights 1/2 and 1/8. -/
theorem centralGapTwo_of_modulus {F : ℝ → ℝ} {A b : ℝ}
    (hAhi : A ≤ 1) (hlo : (C₀-A)/2 ≤ b) (hhi : b ≤ 8/5)
    (zeroA : ∀ t ≤ A, F t=0) (hmod : TrueAperyModulus F N₀ b) : F C₀ ≤ 1 := by
  let x := aperyMass F b C₀
  let y := aperyMass F b (C₀-b)
  have hb : 3/2 ≤ b := by linarith only [hAhi,hlo]
  have h1 : x+x+y ≤ b := by
    have h := hmod.targetWindow [C₀,C₀,C₀-b] (by
        norm_num [List.forall_mem_cons] <;> linarith only [hhi])
      (by norm_num [List.sum_cons] <;> linarith only [hb])
    simpa only [x,y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
      using h
  have h2 : y+y+y+y ≤ b := by
    have h := hmod.targetWindow [C₀-b,C₀-b,C₀-b,C₀-b] (by
        norm_num [List.forall_mem_cons] <;> linarith only [hhi])
      (by norm_num [List.sum_cons] <;> linarith only [hb])
    simpa only [y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
      using h
  have hz : F (C₀-2*b)=0 := zeroA _ (by linarith only [hlo])
  have hf : F C₀=x+y := by
    dsimp only [x,y,aperyMass]
    rw [show C₀-b-b=C₀-2*b by ring,hz]
    ring
  linarith only [h1,h2,hf,hhi]

end JSP000299.Certificates
