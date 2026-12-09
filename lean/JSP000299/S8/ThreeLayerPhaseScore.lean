import JSP000299.S8.ThreeLayerPhaseArc
import JSP000299.S8.ThreeLayerSetup
import JSP000299.RealAperyRows

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- Three exact hand combinations replace the 51-cell eight-phase proof.
Only the middle case needs the genuine three-window arc budget. -/
theorem threeLayers_phase_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (a : ℕ→ℕ) (A : ℝ)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A, F t=0) (hT : TrueAperyModulus F targetR A)
    (hA0 : 10/9≤A) (hA1 : A≤7/6) (hTail : capR≤4*A) :
    F capR≤1 := by
  let C := capR
  let t (i : ℕ) := C-(i:ℝ)*A/8
  let z (i : ℕ) := aperyMass F A (t i)
  have hc : C=59/14 := rfl
  have hN : targetR=10 := rfl
  have hapos : 0<A := by linarith only [hA0]
  have hm (i j : ℕ) (hij : i≤j) : z j≤z i := by
    change aperyMass F A (t j)≤aperyMass F A (t i)
    apply hT.monotone
    dsimp only [t]
    have h : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
    linarith only [mul_le_mul_of_nonneg_right h hapos.le]
  have ht0 (i : ℕ) (hi : i≤17) : 0≤t i := by
    dsimp only [t]
    have H : (i:ℝ)≤17 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right H hapos.le,hA1,hc]
  have row (js : List ℕ) (hjs : ∀ i∈js, i≤17) (hwin : (js.map t).sum≤targetR+A) :
      (js.map z).sum≤A := by
    have H := hT.targetWindow (js.map t) (by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact ht0 i (hjs i hi)) hwin
    simpa only [List.map_map,Function.comp_def] using H
  have hsum : z 0+z 8+z 16=F C := by
    dsimp only [z,t,aperyMass]
    norm_num
    have ht : F (C-3*A)=0 := hz _ (by linarith only [hTail])
    rw [show C-16*A/8=C-2*A by ring,
      show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring,ht]
    ring
  change F C≤1
  by_cases h0 : A≤118/105
  · have h1 := row [0,4,8] (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
      (by norm_num [t]; linarith only [hc,hN,hA0])
    have h2 := row [0,0,12] (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
      (by norm_num [t]; linarith only [hc,hN,hA0])
    have h3 := row [8,16,16,16,16]
      (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
      (by norm_num [t]; linarith only [hc,hN,hA0])
    norm_num at h1 h2 h3
    linarith only [hsum,h0,h1,h2,h3,hm 4 8 (by decide),hm 12 16 (by decide)]
  · have hlo := le_of_not_ge h0
    have h011 := row [0,0,11]
      (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
      (by norm_num [t]; linarith only [hc,hN,hlo])
    have h038 := row [0,3,8]
      (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
      (by norm_num [t]; linarith only [hc,hN,hlo])
    norm_num at h011 h038
    by_cases hmid : A≤8/7
    · have h181616 := row [1,8,16,16]
        (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
        (by norm_num [t]; linarith only [hc,hN,hlo])
      have h081617 := row [0,8,16,17]
        (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
        (by norm_num [t]; linarith only [hc,hN,hlo])
      have h091616 := row [0,9,16,16]
        (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
        (by norm_num [t]; linarith only [hc,hN,hlo])
      norm_num at h181616 h081617 h091616
      have H := realized_three_apery_arc_budget p a (E:=C) (δ:=A/8) hapos (by positivity)
        (by linarith only [hapos]) (by linarith only [hA1,hc]) hA ha
      have hArc : (z 0-z 1)+(z 8-z 9)+(z 16-z 17)≤A/8 := by
        dsimp only [z,t]
        norm_num
        rw [show C-9*A/8=C-A-A/8 by ring,
          show C-16*A/8=C-2*A by ring,show C-17*A/8=C-2*A-A/8 by ring]
        exact H
      linarith only [hArc,h011,h038,h181616,h081617,h091616,hm 3 8 (by decide),
        hm 11 16 (by decide),hsum,hmid]
    · have hlarge : 8/7≤A := le_of_not_ge hmid
      have h081616 := row [0,8,16,16]
        (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega)
        (by norm_num [t]; linarith only [hc,hN,hlarge])
      norm_num at h081616
      linarith only [h011,h038,h081616,hm 3 8 (by decide),hm 11 16 (by decide),hsum,hA1]

end JSP000299.S8
