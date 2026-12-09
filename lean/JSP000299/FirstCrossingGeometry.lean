import JSP000299.FirstCrossingRows
import JSP000299.LevSelectedWindowLimit

namespace JSP000299

/-- Genuine mass and span constraints in the only hard range of 79/280.
A and B are the actual limits of the least and largest early members. -/
structure FirstCrossHard (A B w : ℝ) : Prop where
  a_lo : 7/3≤A
  a_hi : A≤18/7
  b_hi : B≤firstCrossC-A
  mass : (3-A)/2<w

theorem FirstCrossHard.type_pair {A B w : ℝ} {g κ : ℕ}
    (h : FirstCrossHard A B w) (hg : 0<g) (hk : 0<κ)
    (hs : (g:ℝ)*(κ:ℝ)*w≤B-A) :
    (g=1 ∧ (κ=1 ∨ κ=2)) ∨ (g=2 ∧ κ=1) := by
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hc : firstCrossC=79/14 := rfl
  have hp : 0<w := by linarith
  have hlim : g*κ≤2 := by
    by_contra! hb
    have H : (3:ℝ) ≤ (g:ℝ)*(κ:ℝ) := by exact_mod_cast hb
    have := mul_le_mul_of_nonneg_right H hp.le
    linarith only [this,hs,hB,hw,hlo,hc]
  rcases (show g=1∨g=2∨3≤g by omega) with h|h|h
  · subst g
    simp only [one_mul] at hlim
    exact Or.inl ⟨rfl,by omega⟩
  · subst g
    exact Or.inr ⟨rfl,by omega⟩
  · have H := Nat.mul_le_mul_left g (show 1≤κ by omega)
    rw [Nat.mul_one] at H
    omega

theorem FirstCrossHard.g1κ2_seven {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : 2*w≤B-A) :
    let D := 4*(B-A)-6*w
    7*A+D<20 ∧ 20<7*B-D := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  constructor <;> linarith only [hlo,hhi,hB,hw,hC,hspan]

theorem FirstCrossHard.g2_even_seven {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : 2*w≤B-A) :
    let D := 2*(B-A)-4*w
    7*A+D<20 ∧ 20<7*B-D := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  constructor <;> linarith only [hlo,hhi,hB,hw,hC,hspan]

theorem FirstCrossHard.g1κ1_edges {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : w≤B-A) :
    let D := 2*(B-A)-2*w
    7*A+D<20 ∧ 20<8*B-D := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  constructor <;> linarith only [hlo,hhi,hB,hw,hC,hspan]

/-- The one-class rank-one sequence leaves at most 5/14 mass in the
early band and the two strict forbidden windows overlap. -/
theorem FirstCrossHard.g1κ1_upper_chain {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : w≤B-A)
    (h7 : 7*B-(2*(B-A)-2*w)≤20)
    (h8 : 20≤8*A+(2*(B-A)-2*w))
    (hendpoint : 7*w≤20-7*A) :
    let D := 2*(B-A)-2*w
    w≤5/14 ∧
    (20-5*B+D)/2 < firstCrossC-A ∧
    20-6*B+D < (20-5*A-D)/2 ∧
    61/14 < 20-6*A-D := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  have hcombine : 7*w≤13*A-30 := by linarith only [h7,h8]
  have hw' : w≤5/14 := by
    by_cases he : A≤5/2
    · linarith only [hcombine,he]
    · linarith only [hendpoint,he]
  have hAl : 17/7<A := by linarith only [hcombine,hw]
  refine ⟨hw',?_,?_,?_⟩
  · linarith only [hAl,hB,hC,hw,hspan]
  · linarith only [hAl,hw,hspan]
  · linarith only [h7,hhi,hw]

/-- For odd least element with true step two, the even upper window up
through 61/14 lies inside the six-fold translated Lev exclusion. -/
theorem FirstCrossHard.g2_even_window {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : 2*w≤B-A) :
    let D := 2*(B-A)-4*w
    61/14 + 6*A+D < 20 ∧
    20 < firstCrossC-A+6*B-D := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  constructor <;> linarith only [hlo,hhi,hB,hw,hC,hspan]

/-- The strict windows for odd upper points. The gap between the two
last windows has width at most the positive part of twice A minus 5. -/
theorem FirstCrossHard.g2_odd_windows {A B w : ℝ}
    (h : FirstCrossHard A B w) (hspan : 2*w≤B-A) :
    let D := 2*(B-A)-4*w
    let R := (20-4*A-D)/2
    let L := 20-5*B+D
    (20-3*B+D)/3 < 11/3 ∧ 4 < (20-3*A-D)/3 ∧
    (20-4*B+D)/2 < 4 ∧ 4 < R ∧
    L < 5 ∧ firstCrossC < 20-5*A-D ∧
    L-R ≤ 2*A-5 := by
  dsimp only
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hlo,hhi,hB,hw,hC,hspan]

/-- Once each congruence piece has its actual bound, the split mass cannot
exceed one. This includes the cutoff A=5/2. -/
theorem FirstCrossHard.g2_final_execution {A B w Fe Fo₁ Fo₂ : ℝ}
    (h : FirstCrossHard A B w) (hspan : 2*w≤B-A)
    (he : Fe≤(firstCrossC-5)/2) (h₁ : Fo₁≤1/6) (h₂ : Fo₂≤max 0 (2*A-5)/2) :
    w+Fe+Fo₁+Fo₂≤1 := by
  obtain ⟨hlo,hhi,hB,hw⟩ := h
  have hC : firstCrossC=79/14 := rfl
  by_cases H : 2*A-5≤0
  · rw [max_eq_left H] at h₂
    linarith only [hlo,hhi,hB,hspan,he,h₁,h₂,hC]
  · rw [max_eq_right (le_of_not_ge H)] at h₂
    linarith only [hlo,hhi,hB,hspan,he,h₁,h₂,hC]

end JSP000299
