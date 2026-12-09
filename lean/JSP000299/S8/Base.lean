import JSP000299.FourthCrossingLowBands

open Filter Topology
namespace JSP000299.S8
open Certificates

def targetQ : ℚ := 10
def capQ : ℚ := 59/14

noncomputable def targetR : ℝ := 10
noncomputable def capR : ℝ := 59/14

theorem partial_dual {m L : ℕ} (d : NaturalLayerDual m L) (hd : d.Valid targetQ capQ)
    (F : ℝ→ℝ) (b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hwin : ((L:ℝ)-1)*b≤capR) (hb₀ : (d.low:ℝ)≤b) (hb₁ : b≤(d.high:ℝ)) :
    F capR-F (capR-(L:ℝ)*b)≤1 := by
  have hN : (targetQ:ℝ)=targetR := by norm_num [targetQ,targetR]
  have hc : (capQ:ℝ)=capR := by norm_num [capQ,capR]
  rw [←hN] at hT
  rw [←hc] at hwin ⊢
  exact d.sound_partial targetQ capQ hd F b hT hwin hb₀ hb₁

theorem use_dual {m L : ℕ} (d : NaturalLayerDual m L) (hd : d.Valid targetQ capQ)
    (F : ℝ→ℝ) (b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hwin : (L:ℝ)*b≤capR) (hTail : F (capR-(L:ℝ)*b)=0)
    (hb₀ : (d.low:ℝ)≤b) (hb₁ : b≤(d.high:ℝ)) : F capR≤1 := by
  have H := partial_dual d hd F b hT (by linarith only [hwin,hT.positive]) hb₀ hb₁
  rwa [hTail,sub_zero] at H

export FourthCrossing (modulus_lip no_selected_of_modulus_score)

end JSP000299.S8
