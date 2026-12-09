import JSP000299.S8.ThreeLayerSetup

namespace JSP000299.S8
open Certificates

/-- Three inexpensive true rows cover the bottom of the three-layer
range directly, through 10/9 (slightly past 31/28). -/
theorem threeLayers_lower_simple_score
    (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0)
    (hA0 : capR≤4*A) (hA1 : 3*A≤capR) (hA2 : A≤10/9) :
    F capR≤1 := by
  let C := capR
  let R := aperyMass F A
  let x := R C
  let y := R (C-A)
  let z := R (C-2*A)
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have ha : 0<A := hT.positive
  have hz' : F (C-3*A)=0 := hz _ (by linarith only [hA0])
  have hsum : x+y+z=F C := by
    dsimp only [x,y,z,R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring,hz']
    ring
  have h12 := apery_two_threshold_row F hT 1 2 (C:=C) (D:=C-A)
    (by rw [hc]; positivity) (by linarith only [hA1,ha])
    (by norm_num; linarith only [hA0,hc,hn])
  have h20 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-2*A)
    (by rw [hc]; positivity) (by linarith only [hA1,ha])
    (by norm_num; linarith only [hA0,hc,hn])
  have hyz := apery_two_threshold_row F hT 2 2 (C:=C-A) (D:=C-2*A)
    (by linarith only [hA1,ha]) (by linarith only [hA1,ha])
    (by norm_num; linarith only [hA0,hc,hn])
  norm_num at h12 h20 hyz
  change x+2*y≤A at h12
  change 2*x+z≤A at h20
  change 2*y+2*z≤A at hyz
  change F C≤1
  linarith only [h12,h20,hyz,hsum,hA2]

end JSP000299.S8
