import JSP000299.S8.ThreeLayerCentered

namespace JSP000299.S8

/-- Exact affine endpoints of the open forbidden interval forced by
j copies from the dense early section and k copies of a selected point. -/
noncomputable def leftEnd (A L w : ℝ) (j k : ℕ) : ℝ :=
  (10-(j:ℝ)*(A+L)+2*(L-w))/(k:ℝ)

noncomputable def rightEnd (A L w : ℝ) (j k : ℕ) : ℝ :=
  (10-(j:ℝ)*A-2*(L-w))/(k:ℝ)

structure ThreeLayerGeometry (A L w : ℝ) : Prop where
  above : 17/14≤A
  below : A≤127/98
  mass : 5/42<w
  slope : 2*A/5-27/70<w
  span : w≤L
  lowOnly : L≤135/56-7*A/4
  sevenRight : 7*A+5*L+2*w≤10
  eitherEnd : 5/4≤A ∨ (A≤5/4 ∧ A+L≤61/42 ∧ 10≤8*A+2*(L-w))

structure ThreeLayerLayout (A L w : ℝ) : Prop where
  earlyLeft : leftEnd A L w 5 2 < capR-2*A
  earlyOverlap1 : leftEnd A L w 6 1 < rightEnd A L w 5 2
  earlyOverlap2 : leftEnd A L w 4 2 < rightEnd A L w 6 1
  earlyRight : capR-2*A < middleLeft A L w
  middleLength : middleLeft A L w < gapD A
  gapFits : gapD A≤3
  highLeft : leftEnd A L w 3 2 < 3
  highOverlap : 3 < rightEnd A L w 3 2
  highBefore : rightEnd A L w 3 2 < rightEnd A L w 5 1
  lastWidth : leftEnd A L w 5 1 < rightEnd A L w 5 1
  reflectionLeft : rightEnd A L w 5 1 ≤ 5-A
  reflectionRight : 3*A+2*(L-w) < capR
  chargeLow : (3*A+2*(L-w))+leftEnd A L w 5 1+2*(A+L) ≤ 10
  chargeHigh : 10≤capR+rightEnd A L w 3 2+2*(A+L)

/-- The overlapping forbidden intervals and reflected charge satisfy the
same linear endpoint inequalities on both sides of 5/4. -/
theorem threeLayer_layout {A L w : ℝ} (h : ThreeLayerGeometry A L w) :
    ThreeLayerLayout A L w := by
  rcases h with ⟨h₀,h₁,hm,hw,hs,hL,h7,hcases⟩
  have hc : capR=59/14 := rfl
  have hd : gapD A=135/28-3*A/2 := rfl
  have hM : middleLeft A L w=5-2*A-(L-w) := rfl
  have hp : 0≤L-w := sub_nonneg.mpr hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [leftEnd,rightEnd,Nat.cast_ofNat,div_one,hc,hd,hM]
    rcases hcases with hA|⟨hA,hU,h8⟩
    · linarith only [h₀,h₁,hm,hw,hs,hL,h7,hp,hA]
    · linarith only [h₀,h₁,hm,hw,hs,hL,h7,hp,hA,hU,h8]

end JSP000299.S8
