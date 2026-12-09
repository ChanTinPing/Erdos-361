import JSP000299.SmallCrossingProfile
import Mathlib.Tactic.NormNum

open Filter Topology
namespace JSP000299
open Certificates

theorem apery_two_threshold_row (F : ℝ → ℝ) {N a C D : ℝ}
    (ha : TrueAperyModulus F N a) (u v : ℕ) (hC : 0≤C) (hD : 0≤D)
    (h : (u : ℝ)*C+(v : ℝ)*D ≤ N+a) :
    (u : ℝ)*aperyMass F a C+(v : ℝ)*aperyMass F a D ≤ a := by
  have ht (s : ℝ) (hs : s ∈ List.replicate u C ++ List.replicate v D) : 0≤s := by
    rcases List.mem_append.mp hs with hh|hh
    · rwa [List.eq_of_mem_replicate hh]
    · rwa [List.eq_of_mem_replicate hh]
  have hB := ha.targetWindow _ ht
    (by simpa only [List.sum_append,List.sum_replicate,nsmul_eq_mul] using h)
  simpa only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    using hB

/-- S1: all exceptional two-layer rows at the crossing c7=9/56, followed
by the actual 12-fold endpoint bound on the early window. -/
theorem smallCrossing7_twoLayers
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ → ℕ) (a : ℝ)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hN : Tendsto (fun k => (n k : ℝ)/scale k) atTop (𝓝 (56:ℝ)))
    (ha : TrueAperyModulus F 56 a) (hzero : ∀ t≤a, F t=0)
    (hlo : 3≤a) (hhi : 2*a≤9) : F 9≤1 := by
  let X := aperyMass F a 9
  let Y := F (9-a)
  have hy : aperyMass F a (9-a)=Y := by
    rw [aperyMass,hzero (9-a-a) (by linarith),sub_zero]
  have hPart : F 9=X+Y := by simp only [X,Y,aperyMass,sub_add_cancel]
  have row (u v : ℕ) (h : (u : ℝ)*9+(v : ℝ)*(9-a)≤56+a) :
      (u : ℝ)*X+(v : ℝ)*Y≤a := by
    simpa only [X,hy] using apery_two_threshold_row F ha u v
      (by norm_num) (by linarith : 0≤9-a) h
  rw [hPart]
  by_cases h₁ : a≤7/2
  · have H₁ := row 3 4 (by norm_num; linarith)
    have H₂ := row 4 3 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith
  by_cases h₂ : a≤4
  · have H := row 4 4 (by norm_num; linarith)
    norm_num at H
    linarith
  by_cases h₃ : a≤21/5
  · have H₁ := row 3 6 (by norm_num; linarith)
    have H₂ := row 5 3 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith
  by_cases h₄ : a≤13/3
  · have H₁ := row 4 5 (by norm_num; linarith)
    have H₂ := row 5 3 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith
  · have H₁ := row 6 1 (by norm_num; linarith)
    have H₂ := repeated_fixedWindow_endpoint_bound p n 12 (by decide)
      (U:=a) (V:=9-a) (by linarith) (by linarith) hn hN
    rw [hzero a le_rfl,sub_zero] at H₂
    have HM : (12 : ℝ)*(9-a)-56≤56-12*a := by linarith
    norm_num at H₁
    change 12*F (9-a)≤max (56-12*a) (12*(9-a)-56) at H₂
    rw [max_eq_left HM] at H₂
    change 12*Y≤56-12*a at H₂
    linarith

/-- S2: all exceptional two-layer rows at c6=4/21, including the forced
gap and the 11-fold endpoint argument past a=7/2. -/
theorem smallCrossing6_twoLayers
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ → ℕ) (a : ℝ)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hN : Tendsto (fun k => (n k : ℝ)/scale k) atTop (𝓝 (42:ℝ)))
    (ha : TrueAperyModulus F 42 a) (hzero : ∀ t≤a, F t=0) (hmono : Monotone F)
    (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : 8≤3*a) (hhi : 2*a≤8) : F 8≤1 := by
  let X := aperyMass F a 8
  let Y := F (8-a)
  have hy : aperyMass F a (8-a)=Y := by
    rw [aperyMass,hzero (8-a-a) (by linarith),sub_zero]
  have hPart : F 8=X+Y := by simp only [X,Y,aperyMass,sub_add_cancel]
  have row (u v : ℕ) (h : (u : ℝ)*8+(v : ℝ)*(8-a)≤42+a) :
      (u : ℝ)*X+(v : ℝ)*Y≤a := by
    simpa only [X,hy] using apery_two_threshold_row F ha u v
      (by norm_num) (by linarith : 0≤8-a) h
  by_cases h₁ : a≤3
  · have H := row 3 3 (by norm_num; linarith)
    norm_num at H
    rw [hPart]
    linarith
  by_cases h₂ : a≤10/3
  · have H₁ := row 3 4 (by norm_num; linarith)
    have H₂ := row 4 2 (by norm_num; linarith)
    norm_num at H₁ H₂
    rw [hPart]
    linarith
  by_cases h₃ : a≤7/2
  · have H₁ := row 2 6 (by norm_num; linarith)
    have H₂ := row 5 1 (by norm_num; linarith)
    norm_num at H₁ H₂
    rw [hPart]
    linarith
  by_cases h₄ : 42/11≤a
  · have hfit : (6:ℝ)*(6+1)+a≤(6:ℝ)*(a+a) := by linarith
    have H := smallCrossing_adjustableModulus F 6 a a (by decide)
      (by norm_num; linarith) (by norm_num; exact ha) hzero hunit (Or.inr hfit)
    norm_num at H
    exact H
  by_contra! hbad
  let D : ℝ := (42-6*a)/5
  have hGap0 : 0<D := by dsimp only [D]; linarith
  have hGapLeft : (6:ℝ)*(6+1-a)≤(6-1)*D := by dsimp only [D]; linarith
  have hGapMid : D≤8-a := by dsimp only [D]; linarith
  have hGapEnd : 8-a≤(6:ℝ) := by linarith
  have hpflat := smallCrossing_adjustableGap p n 6 a (by decide) hn hdeep
    (by norm_num; exact hN) hzero hmono hunit (by norm_num; exact hbad)
    hGap0 hGapLeft hGapMid (by norm_num; linarith only [hGapEnd])
  have H₁ := repeated_fixedWindow_endpoint_bound p n 11 (by decide) (U:=a) (V:=D)
    (by linarith) (by dsimp only [D]; linarith) hn hN
  rw [hzero a le_rfl,sub_zero] at H₁
  change (11:ℝ)*F D≤max (42-11*a) (11*D-42) at H₁
  have hmax : 42-11*a≤11*D-42 := by dsimp only [D]; linarith
  rw [max_eq_right hmax] at H₁
  change Y=F D at hpflat
  rw [←hpflat] at H₁
  have H₂ := row 4 3 (by norm_num; linarith)
  norm_num at H₂
  rw [hPart] at hbad
  dsimp only [D] at H₁
  linarith

end JSP000299
