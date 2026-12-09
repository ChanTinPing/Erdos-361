import JSP000299.ThirdCrossingRows
import JSP000299.RepeatedEndpointLimit
import JSP000299.Certificates.CentralRealization

open Filter Topology

namespace JSP000299.ThirdCrossing
open Certificates

/-- Four-layer duals with two adjustable thresholds in the only gap
between exact ordinary row certificates. -/
theorem four_layers
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (a : ℝ)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (ht : TrueAperyModulus F targetR a) (hz : ∀ t≤a, F t=0)
    (hl : 4*a≤capR) (hh : capR≤5*a) : F capR≤1 := by
  let C := capR
  let N := targetR
  have hC : C=67/12 := rfl
  have hT : N=55/3 := rfl
  have hlo : (↑(4:ℕ):ℝ)*a≤C := by simpa using hl
  have hhi : C≤((↑(4:ℕ):ℝ)+1)*a := by norm_num; exact hh
  have ha := ht.positive
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  by_cases h1 : a≤55/48
  · exact use_dual ordinary4band0 ordinary4band0_valid F a ht hlo hhi hz
      (by norm_num [ordinary4band0]; linarith only [hC,hh])
      (by norm_num [ordinary4band0]; exact h1)
  by_cases h2 : a≤5/4
  · apply balanced_budget_le_one F N a C 5 4 (by decide) (by decide) ht hz hu hlo hhi
      (by norm_num [hC,hT]) (by norm_num; linarith only [h2])
    norm_num
    linarith only [hC,hT,le_of_not_ge h1]
  by_cases h3 : a≤75/58
  · exact use_dual ordinary4band1 ordinary4band1_valid F a ht hlo hhi hz
      (by norm_num [ordinary4band1]; linarith only [le_of_not_ge h2])
      (by norm_num [ordinary4band1]; exact h3)
  by_cases h4 : a≤83/64
  · exact use_dual ordinary4band2 ordinary4band2_valid F a ht hlo hhi hz
      (by norm_num [ordinary4band2]; linarith only [le_of_not_ge h3])
      (by norm_num [ordinary4band2]; exact h4)
  let R := aperyMass F a
  let x := R C
  let y := R (C-a)
  let z := R (C-2*a)
  let w := R (C-3*a)
  have hw : w=F (C-3*a) := by
    dsimp only [w,R,aperyMass]
    have he : C-3*a-a=C-4*a := by ring
    rw [he,hz (C-4*a) (by linarith only [hh]),sub_zero]
  have total : F C=x+y+z+w := by
    rw [hw]
    dsimp only [x,y,z,R,aperyMass]
    rw [show C-a-a=C-2*a by ring,show C-2*a-a=C-3*a by ring]
    ring
  have row (g : List (ℕ×ℝ)) (h : ∀ t∈g, 0≤t.2)
      (hb : (g.map (fun t => (t.1:ℝ)*t.2)).sum≤N+a) :
      (g.map (fun t => (t.1:ℝ)*R t.2)).sum≤a := real_apery_row_bound F ht g h hb
  by_cases h5 : a≤4/3
  · let U := N+a-3*C
    let V := N+2*a-3*C
    let d := 4-3*a
    have hU0 : 0≤U := by dsimp only [U]; linarith only [hC,hT,le_of_not_ge h4]
    have hV0 : 0≤V := by dsimp only [V]; linarith only [hC,hT,le_of_not_ge h4]
    have hD : 0≤d := by dsimp only [d]; linarith only [h5]
    have hEq1 : C-2*a-U=d := by dsimp only [U,d]; linarith only [hC,hT]
    have hEq2 : C-a-V=d := by dsimp only [V,d]; linarith only [hC,hT]
    have lip {s t : ℝ} (h : s≤t) : R t-R s≤t-s := by
      dsimp only [R,aperyMass]
      linarith only [hu s t h,hm (sub_le_sub_right h a)]
    have hwu : w≤R U := ht.monotone (by dsimp only [U]; linarith only [hC,hT,le_of_not_ge h4])
    have hzu : z-R U≤d := by
      have H := lip (show U≤C-2*a by linarith only [hEq1,hD])
      change z-R U≤C-2*a-U at H
      linarith only [H,hEq1]
    have hyv : y-R V≤d := by
      have H := lip (show V≤C-a by linarith only [hEq2,hD])
      change y-R V≤C-a-V at H
      linarith only [H,hEq2]
    have hx1 := row [(3,C),(1,U)] (by simp; constructor <;> linarith only [hU0,hC])
      (by norm_num; dsimp only [U]; linarith)
    have hx2 := row [(2,C),(1,C-a),(1,V)] (by simp; exact ⟨by linarith only [hC],by linarith only [hl,ha],hV0⟩)
      (by norm_num; dsimp only [V]; linarith)
    norm_num at hx1 hx2
    change 3*x+R U≤a at hx1
    change 2*x+(y+R V)≤a at hx2
    by_cases h6 : a≤13/10
    · have h1 := row [(3,C-a),(2,C-2*a)]
        (by simp; constructor <;> linarith only [hl,ha])
        (by norm_num; linarith only [hC,hT,le_of_not_ge h4])
      have h2 := row [(2,C),(1,C-2*a),(3,C-3*a)]
        (by simp; exact ⟨by linarith only [hC],by linarith only [hl,ha],by linarith only [hl,ha]⟩)
        (by norm_num; linarith only [hC,hT,le_of_not_ge h4])
      norm_num at h1 h2
      change 3*y+2*z≤a at h1
      change 2*x+(z+3*w)≤a at h2
      rw [show capR=C from rfl,total]
      dsimp only [d] at hzu
      linarith only [h1,h2,hx1,hzu,hwu,h6]
    · have h1 := row [(4,C-3*a),(3,C-a)]
        (by simp; constructor <;> linarith only [hl,ha])
        (by norm_num; linarith only [hC,hT,le_of_not_ge h4])
      have h2 := row [(1,C-3*a),(6,C-2*a)]
        (by simp; constructor <;> linarith only [hl,ha])
        (by norm_num; linarith only [hC,hT,le_of_not_ge h4])
      norm_num at h1 h2
      change 4*w+3*y≤a at h1
      change w+6*z≤a at h2
      rw [show capR=C from rfl,total]
      dsimp only [d] at hyv hzu
      linarith only [h1,h2,hx1,hx2,hzu,hyv,le_of_not_ge h6]
  by_cases h6 : a≤26/19
  · exact use_dual ordinary4band3 ordinary4band3_valid F a ht hlo hhi hz
      (by norm_num [ordinary4band3]; linarith only [le_of_not_ge h5])
      (by norm_num [ordinary4band3]; exact h6)
  have h1 := row [(2,C),(2,C-a)] (by simp; constructor <;> linarith only [hC,hl,ha])
    (by norm_num; linarith only [hC,hT,le_of_not_ge h5])
  have h2 := row [(6,C-2*a)] (by simp; linarith only [hl,ha])
    (by norm_num; linarith only [hC,hT,le_of_not_ge h5])
  norm_num at h1 h2
  change 2*x+2*y≤a at h1
  change 6*z≤a at h2
  have H := repeated_fixedWindow_endpoint_bound p n 13 (by decide)
    (U:=a) (V:=C-3*a) ha (by linarith only [hl]) hn hN
  rw [hz a le_rfl,sub_zero,←hw] at H
  change 13*w≤max (N-13*a) (13*(C-3*a)-N) at H
  rw [show capR=C from rfl,total]
  rcases le_total (N-13*a) (13*(C-3*a)-N) with Hm|Hm
  · rw [max_eq_right Hm] at H
    linarith only [H,h1,h2,hC,hT,le_of_not_ge h6]
  · rw [max_eq_left Hm] at H
    linarith only [H,h1,h2,hC,hT,le_of_not_ge h6]

end JSP000299.ThirdCrossing
