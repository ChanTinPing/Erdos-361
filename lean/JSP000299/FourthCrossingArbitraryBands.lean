import JSP000299.FourthCrossingLowBands

namespace JSP000299.FourthCrossing
open Certificates

theorem low_three_score (F : ℝ→ℝ) (b : ℝ)
    (hA : TrueAperyModulus F targetR b) (hm : Monotone F)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hb0 : 23/20≤b) (hb1 : b≤4/3) (hz : F (capR-3*b)=0) : F capR≤1 := by
  let C := capR
  let N := targetR
  have hc : C=23/5 := rfl
  have hn : N=12 := rfl
  have hwin : ((↑(3:ℕ):ℝ)-1)*b≤capR := by norm_num; linarith only [hc,hb1]
  by_cases h1 : b≤11/9
  · have H := partial_dual mod3a mod3a_valid F b hA hwin (by norm_num [mod3a]; exact hb0)
      (by norm_num [mod3a]; exact h1)
    norm_num only [Nat.cast_ofNat] at H
    rwa [hz,sub_zero] at H
  by_cases h2 : b≤19/15
  · have H := partial_dual mod3b mod3b_valid F b hA hwin
      (by norm_num [mod3b]; exact le_of_not_ge h1) (by norm_num [mod3b]; exact h2)
    norm_num only [Nat.cast_ofNat] at H
    rwa [hz,sub_zero] at H
  let R := aperyMass F b
  let x := R C
  let y := R (C-b)
  let z := R (C-2*b)
  have hsm : F C=x+y+z := by
    dsimp only [x,y,z,R,aperyMass]
    rw [show C-b-b=C-2*b by ring,show C-2*b-b=capR-3*b by dsimp only [C]; ring,hz]
    ring
  have hCB : 0≤C-b := by linarith only [hc,hb1]
  have hCB2 : 0≤C-2*b := by linarith only [hc,hb1]
  by_cases h3 : b≤32/25
  · let d := 32/5-5*b
    let t := C-b-d
    let u := C-2*b-d
    have hd : 0≤d := by dsimp only [d]; linarith only [h3]
    have ht0 : 0≤t := by dsimp only [t,d]; linarith only [hc,le_of_not_ge h2]
    have hu0 : 0≤u := by dsimp only [u,d]; linarith only [hc,le_of_not_ge h2]
    have H1 := apery_two_threshold_row F hA 3 1 (C:=C-b) (D:=t)
      hCB ht0 (by norm_num; dsimp only [t,d]; linarith only [hc,hn])
    have H2 := real_apery_row_bound F hA [(2,C),(1,C-2*b),(1,u)]
      (by simp; exact ⟨by linarith only [hc],sub_nonneg.mp hCB2,hu0⟩)
      (by norm_num; dsimp only [u,d]; linarith only [hc,hn])
    norm_num at H1 H2
    change 3*y+R t≤b at H1
    change 2*x+(z+R u)≤b at H2
    have Hy := modulus_lip F b hm hu (show t≤C-b by dsimp only [t]; linarith only [hd])
    have Hz := modulus_lip F b hm hu (show u≤C-2*b by dsimp only [u]; linarith only [hd])
    change y-R t≤C-b-t at Hy
    change z-R u≤C-2*b-u at Hz
    dsimp only [t,u,d] at Hy Hz
    change F C≤1
    linarith only [H1,H2,Hy,Hz,hsm,le_of_not_ge h2]
  · have H1 := apery_two_threshold_row F hA 0 4 (C:=C) (D:=C-b)
      (by norm_num [hc]) hCB (by norm_num; linarith only [hc,hn,le_of_not_ge h3])
    have H2 := apery_two_threshold_row F hA 2 2 (C:=C) (D:=C-2*b)
      (by norm_num [hc]) hCB2 (by norm_num; linarith only [hc,hn,le_of_not_ge h3])
    norm_num at H1 H2
    change 4*y≤b at H1
    change 2*x+2*z≤b at H2
    change F C≤1
    linarith only [H1,H2,hsm,hb1]

theorem low_four_score (F : ℝ→ℝ) (b : ℝ)
    (hA : TrueAperyModulus F targetR b) (hm : Monotone F)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hb0 : 23/25≤b) (hb1 : b≤132/125 ∨ (16/15≤b∧b≤59/54))
    (hz : F (capR-4*b)=0) : F capR≤1 := by
  let C := capR
  let N := targetR
  have hc : C=23/5 := rfl
  have hn : N=12 := rfl
  have hwin : ((↑(4:ℕ):ℝ)-1)*b≤capR := by
    norm_num
    rcases hb1 with h|⟨_,h⟩ <;> linarith only [hc,h]
  have use {m : ℕ} (d : NaturalLayerDual m 4) (hd : d.Valid targetQ capQ)
      (hlo : (d.low:ℝ)≤b) (hhi : b≤(d.high:ℝ)) : F capR≤1 := by
    have H := partial_dual d hd F b hA hwin hlo hhi
    norm_num only [Nat.cast_ofNat] at H
    rwa [hz,sub_zero] at H
  rcases hb1 with hb|⟨hB0,hB1⟩
  · by_cases h1 : b≤1
    · exact use mod4a mod4a_valid (by norm_num [mod4a]; exact hb0) (by norm_num [mod4a]; exact h1)
    by_cases h2 : b≤26/25
    · exact use mod4b mod4b_valid (by norm_num [mod4b]; exact le_of_not_ge h1) (by norm_num [mod4b]; exact h2)
    let R := aperyMass F b
    let x := R C
    let y := R (C-b)
    let z := R (C-2*b)
    let w := R (C-3*b)
    let s := N-3*C+4*b
    have hsm : F C=x+y+z+w := by
      dsimp only [x,y,z,w,R,aperyMass]
      rw [show C-b-b=C-2*b by ring,show C-2*b-b=C-3*b by ring,
        show C-3*b-b=capR-4*b by dsimp only [C]; ring,hz]
      ring
    have hC1 : 0≤C-b := by linarith only [hc,hb]
    have hC2 : 0≤C-2*b := by linarith only [hc,hb]
    have hC3 : 0≤C-3*b := by linarith only [hc,hb]
    have hs0 : 0≤s := by dsimp only [s]; linarith only [hc,hn,le_of_not_ge h2]
    have hSC : s≤C-2*b := by dsimp only [s]; linarith only [hc,hn,hb]
    have H1 := apery_two_threshold_row F hA 3 1 (C:=C-b) (D:=s)
      hC1 hs0 (by norm_num; dsimp only [s]; linarith only [hc,hn])
    have H2 := apery_two_threshold_row F hA 2 1 (C:=C) (D:=C-b)
      (by norm_num [hc]) hC1 (by norm_num; linarith only [hc,hn,le_of_not_ge h2])
    have H3 := apery_two_threshold_row F hA 4 2 (C:=C-3*b) (D:=C-b)
      hC3 hC1 (by norm_num; linarith only [hc,hn,le_of_not_ge h2])
    have H4 := apery_two_threshold_row F hA 2 4 (C:=C-3*b) (D:=C-2*b)
      hC3 hC2 (by norm_num; linarith only [hc,hn,le_of_not_ge h2])
    norm_num at H1 H2 H3 H4
    change 3*y+R s≤b at H1
    change 2*x+y≤b at H2
    change 4*w+2*y≤b at H3
    change 2*w+4*z≤b at H4
    have H := modulus_lip F b hm hu hSC
    change z-R s≤C-2*b-s at H
    dsimp only [s] at H
    change F C≤1
    linarith only [H1,H2,H3,H4,H,hsm,hc,hn,hb]
  · by_cases h1 : b≤37/34
    · exact use mod4c mod4c_valid (by norm_num [mod4c]; exact hB0)
        (by norm_num [mod4c]; exact h1)
    by_cases h2 : b≤12/11
    · exact use mod4d mod4d_valid (by norm_num [mod4d]; exact le_of_not_ge h1)
        (by norm_num [mod4d]; exact h2)
    · exact use mod4e mod4e_valid (by norm_num [mod4e]; exact le_of_not_ge h2)
        (by norm_num [mod4e]; exact hB1)

end JSP000299.FourthCrossing
