import JSP000299.FourthCrossingArbitraryBands

namespace JSP000299.FourthCrossing
open Certificates

set_option maxRecDepth 8192

def fiveA : NaturalLayerDual 3 5 where
  coeff := ![![2,0,0,0,2],![1,1,0,1,1],![0,1,2,1,0]]
  weight := ![1/4,2/4,2/4]
  low := 23/30
  high := 4/5

theorem fiveA_valid : fiveA.Valid targetQ capQ := by decide +kernel

def fiveB : NaturalLayerDual 5 5 where
  coeff := ![![1,1,1,0,1],![1,1,0,2,0],![1,0,2,1,0],![0,1,3,0,0],![0,0,1,0,7]]
  weight := ![29/64,29/64,6/64,6/64,5/64]
  low := 4/5
  high := 64/75

theorem fiveB_valid : fiveB.Valid targetQ capQ := by decide +kernel

def fiveC : NaturalLayerDual 5 5 where
  coeff := ![![2,0,1,0,0],![0,3,0,0,1],![1,1,0,1,2],![1,0,0,4,0],![0,1,2,1,1]]
  weight := ![29/91,12/91,24/91,9/91,31/91]
  low := 64/75
  high := 13/15

theorem fiveC_valid : fiveC.Valid targetQ capQ := by decide +kernel

theorem five_initial_score (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hA0 : capR≤6*A) (hA1 : A≤13/15) (hz : ∀ t≤A, F t=0) : F capR≤1 := by
  have hc : capR=23/5 := rfl
  have h4 : (5-1:ℝ)*A≤capR := by linarith only [hc,hA1]
  have h := hz (capR-5*A) (by linarith only [hA0])
  by_cases H1 : A≤4/5
  · have H := partial_dual fiveA fiveA_valid F A ht (by exact h4)
      (by norm_num [fiveA]; linarith only [hc,hA0]) (by simpa [fiveA] using H1)
    norm_num at H
    simpa only [h,add_zero] using H
  · by_cases H2 : A≤64/75
    · have H := partial_dual fiveB fiveB_valid F A ht (by exact h4)
        (by simpa [fiveB] using (lt_of_not_ge H1).le) (by simpa [fiveB] using H2)
      norm_num at H
      simpa only [h,add_zero] using H
    · have H := partial_dual fiveC fiveC_valid F A ht (by exact h4)
        (by simpa [fiveC] using (lt_of_not_ge H2).le) (by simpa [fiveC] using hA1)
      norm_num at H
      simpa only [h,add_zero] using H

theorem five_partial_score (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hm : Monotone F) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hA0 : 13/15≤A) (hA1 : 5*A≤capR) :
    F capR≤27*A/26+max 0 (9/5-2*A)/2+F (capR-4*A) := by
  let C := capR
  let R := aperyMass F A
  let x := R C
  let y := R (C-A)
  let z := R (C-2*A)
  let w := R (C-3*A)
  have hc : C=23/5 := rfl
  have hn : targetR=12 := rfl
  have Y := real_apery_row_bound F ht [(2,C-A),(1,C-2*A),(1,C-3*A)]
    (by norm_num; exact ⟨by linarith only [hc,hA1],by linarith only [hc,hA1],by linarith only [hc,hA1]⟩)
    (by norm_num; linarith only [hc,hn,hA0])
  have Z := apery_two_threshold_row F ht 3 2 (C:=C-2*A) (D:=C-3*A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have W := apery_two_threshold_row F ht 1 5 (C:=C-2*A) (D:=C-3*A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  norm_num at Y Z W
  change 2*y+(z+w)≤A at Y
  change 3*z+2*w≤A at Z
  change z+5*w≤A at W
  have hsum : x+y+z+w=F C-F (C-4*A) := by
    dsimp only [x,y,z,w,R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring,
      show C-3*A-A=C-4*A by ring]
    ring
  by_cases hA : 9/10≤A
  · rw [max_eq_left (by linarith only [hA])]
    have X := apery_two_threshold_row F ht 2 1 (C:=C) (D:=C-A)
      (by linarith only [hc]) (by linarith only [hc,hA1])
      (by norm_num; linarith only [hc,hn,hA])
    norm_num at X
    change 2*x+y≤A at X
    change F C≤_+_+F (C-4*A)
    linarith only [X,Y,Z,W,hsum]
  · have hA' := (lt_of_not_ge hA).le
    rw [max_eq_right (by linarith only [hA'])]
    let s := targetR+A-2*C
    have hS : 0≤s := by dsimp only [s]; linarith only [hc,hn,hA0]
    have hSY : s≤C-A := by dsimp only [s]; linarith only [hc,hn,hA']
    have X := apery_two_threshold_row F ht 2 1 (C:=C) (D:=s)
      (by linarith only [hc]) hS (by norm_num; dsimp only [s]; linarith)
    have HL := modulus_lip F A hm hu hSY
    norm_num at X
    change 2*x+R s≤A at X
    change y-R s≤C-A-s at HL
    dsimp only [s] at HL
    change F C≤_+_+F (C-4*A)
    linarith only [X,Y,Z,W,hsum,HL,hc,hn]

end JSP000299.FourthCrossing
