import JSP000299.S8.ThreeLayerSetup
import JSP000299.Certificates.CentralPhase
import JSP000299.RealAperyRows

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- A shared two-window arc budget gives the early mass with two rows
and four scalar weights, replacing the 79-cell early-mass data. -/
theorem three_layer_early_mass_aligned
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (a : ℕ→ℕ) (A : ℝ)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A, F t=0) (hT : TrueAperyModulus F targetR A)
    (hA0 : 7/6≤A) (hA1 : A≤37/28) (hTail : capR≤4*A)
    (hbad : 1<F capR) :
    47/84-A/3<F (capR-2*A) := by
  let C := capR
  let d := 37/14-2*A
  let R := aperyMass F A
  let x := R C
  let x' := R (C-d)
  let y := R (C-A)
  let y' := R (C-A-d)
  let z := R (C-2*A)
  have hc : C=59/14 := rfl
  have hN : targetR=10 := rfl
  have hd : 0≤d := by dsimp only [d]; linarith only [hA1]
  have hdA : d<A := by dsimp only [d]; linarith only [hA0]
  have hx' : 0≤C-d := by dsimp only [d]; linarith only [hc,hA0]
  have hy' : 0≤C-A-d := by dsimp only [d]; linarith only [hc,hA0]
  have harc := realized_two_apery_arc_budget p a
    (E:=C+A) (δ:=d) (by linarith only [hA0]) hd hdA
    (by dsimp only [d]; linarith only [hc,hA0]) hA ha
  rw [show C+A-A=C by ring,show C+A-2*A=C-A by ring] at harc
  change x-x'+(y-y')≤d at harc
  have hxmy : y≤x' := hT.monotone (by linarith only [hdA])
  have hrow1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-A-d)
    (by rw [hc]; positivity) hy'
    (by norm_num; dsimp only [d]; linarith only [hc,hN])
  norm_num at hrow1
  change 2*x+y'≤A at hrow1
  have hrow2 := real_apery_row_bound F hT [(1,C),(1,C-d),(1,C-A)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · rw [hc]; positivity
      · exact hx'
      · linarith only [hc,hA1])
    (by norm_num; dsimp only [d]; linarith only [hc,hN])
  norm_num at hrow2
  change x+(x'+y)≤A at hrow2
  have hxy : x+y≤2*A/3+d/6 := by
    linarith only [harc,hxmy,hrow1,hrow2]
  have hz' : F (C-3*A)=0 := hz _ (by linarith only [hTail])
  have hzeq : z=F (C-2*A) := by
    dsimp only [z,R,aperyMass]
    rw [show C-2*A-A=C-3*A by ring,hz',sub_zero]
  have hsum : x+y+z=F C := by
    dsimp only [x,y,R,aperyMass]
    rw [show C-A-A=C-2*A by ring,hzeq]
    ring
  dsimp only [d] at hxy
  rw [←hzeq]
  change 1<F C at hbad
  linarith only [hxy,hsum,hbad]

end JSP000299.S8
