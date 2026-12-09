import JSP000299.SecondCrossingRows
import JSP000299.AdjustableGapLimit
import JSP000299.TwoWindowGapLimit
import JSP000299.SmallCrossingExceptions67

open Filter Topology
namespace JSP000299.SecondCrossing
open Certificates

noncomputable def gap (a : ℝ) : ℝ := (targetR-4*a)/3

theorem not_selected_in_gap
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hz : ∀ t≤A, F t=0) (hu : ∀ s t:ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F capR) (hGap : 0<gap A) :
    ∀ x, gap A≤x→x≤4→¬SelectedLimit S scale x := by
  intro x hx hx'
  apply no_selectedLimit_of_adjustable_cap_test p n 4 (by decide)
    (by norm_num [targetR]) (by norm_num [capR]) (by norm_num [targetR,capR])
    hn hd hN hz hu hbad (hGap.trans_le hx)
  · norm_num; exact hx'
  · unfold gap at hx
    norm_num
    linarith only [hx]

/-- Genuine row `(2,2,0)` used before the three-band rigidity stage. -/
theorem threeLayer_massBudget (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0) (hlo : 3*A≤capR) (hhi : capR≤4*A) (hA : 5/3≤A) :
    F capR≤A/2+F (capR-2*A) := by
  have H := apery_two_threshold_row F ht 2 2 (C:=capR) (D:=capR-A)
    (by norm_num [capR]) (by linarith) (by norm_num [capR,targetR]; linarith)
  norm_num only [Nat.cast_ofNat] at H
  unfold aperyMass at H
  rw [show capR-A-A=capR-2*A by ring] at H
  linarith only [H]

/-- The high three-layer band at 921/3080, via the same genuine
selected support-edge geometry as 7/30. -/
theorem threeLayer_high
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 3*A≤capR) (hhi : capR≤4*A) (hAtop : 58/33≤A) :
    F capR≤1 := by
  obtain ⟨hmono,_,hu⟩ := realized_standard_prefix_bounds p
  have hB := threeLayer_massBudget F A ht hz hlo hhi (by linarith only [hAtop])
  let D := gap A
  let V := capR-2*A
  have hD : D=(targetR-4*A)/3 := rfl
  have hC : capR=307/55 := rfl
  have hT : targetR=56/3 := rfl
  have hA0 : 0<A := by linarith only [hAtop]
  have hlow : A≤D/2 := by linarith only [hD,hT,hC,hlo]
  have hGap : 0<D := by linarith only [hlow,hA0]
  by_contra! hbad
  have hW : F V≤1-A/2 := by
    by_cases hV : V≤D/2
    · have H := repeated_fixedWindow_endpoint_bound p n 10 (by decide) (U:=A) (V:=D/2)
        hA0 hlow hn hN
      rw [hz A le_rfl,sub_zero] at H
      change 10*F (D/2)≤max (targetR-10*A) (10*(D/2)-targetR) at H
      rw [max_eq_left (by linarith only [hD,hT,hC,hlo] :
        10*(D/2)-targetR≤targetR-10*A)] at H
      linarith only [hmono hV,H,hT,hAtop]
    · by_contra! hbig
      have hgap := not_selected_in_gap p n A hn hd hN hz hu hbad hGap
      have H := twoWindow_gap_mass_upper p n a 10 (by decide)
        (A:=A) (D:=D) (U:=2) (V:=V) hA0 hlow (le_of_not_ge hV)
        hN hn ha hA (hz A le_rfl) (by norm_num; exact hgap)
        (by dsimp only [V]; norm_num; linarith only [hC,hAtop])
        (by norm_num; linarith only [hD,hT,hAtop])
        (by norm_num; linarith only [hD,hT,hAtop])
      norm_num only [Nat.cast_ofNat] at H
      rw [max_eq_left (by linarith only [hD,hT,hC,hlo] :
        10*(D/2)-targetR≤targetR-10*A)] at H
      apply not_le_of_gt hbig
      exact H.trans (max_le (by linarith only [hT,hAtop])
        (by linarith only [hD,hT,hAtop]))
  change F capR≤A/2+F V at hB
  linarith only [hB,hW,hbad]

theorem twoLayer_rows (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0) (hlo : 2*A≤capR) (hhi : capR≤3*A) :
    (A≤11/5 → F capR≤1) ∧ F capR≤A/3+2*F (capR-A)/3 := by
  let X := aperyMass F A capR
  let Y := F (capR-A)
  have hy : aperyMass F A (capR-A)=Y := by
    rw [aperyMass,hz (capR-A-A) (by linarith),sub_zero]
  have hsum : F capR=X+Y := by simp only [X,Y,aperyMass,sub_add_cancel]
  have row (u v : ℕ) (h : (u:ℝ)*capR+(v:ℝ)*(capR-A)≤targetR+A) :
      (u:ℝ)*X+(v:ℝ)*Y≤A := by
    have H := apery_two_threshold_row F ht u v (C:=capR) (D:=capR-A) (by norm_num [capR])
      (by linarith only [hlo,ht.positive]) h
    change (u:ℝ)*X+(v:ℝ)*aperyMass F A (capR-A)≤A at H
    rwa [hy] at H
  have H₁ := row 3 1 (by norm_num [capR,targetR]; norm_num [capR] at hhi; linarith)
  have H₂ := row 1 4 (by norm_num [capR,targetR]; norm_num [capR] at hhi; linarith)
  norm_num at H₁ H₂
  constructor
  · intro ha
    rw [hsum]
    linarith only [H₁,H₂,ha]
  · change F capR≤A/3+2*Y/3
    rw [hsum]
    linarith only [H₁]

/-- At the second crossing, the genuine two-layer regime is closed
except for a short true window whose odd/even treatment is a callback. -/
theorem twoLayers_outer_from_residual
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 2*A≤capR) (hhi : capR≤3*A)
    (hres : 11/5<A → A<37/15 → (3-A)/2<F (gap A) → F 4=F (gap A) → 1<F capR → False) :
    F capR≤1 := by
  have hrows := twoLayer_rows F A ht hz hlo hhi
  by_cases hLow : A≤11/5
  · exact hrows.1 hLow
  by_contra! hbad
  let D := gap A
  have hD : D=(targetR-4*A)/3 := rfl
  have hC : capR=307/55 := rfl
  have hT : targetR=56/3 := rfl
  have hGap : 0<D := by linarith only [hD,hC,hT,hlo]
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hG := not_selected_in_gap p n A hn hd hN hz hu hbad hGap
  have hA8 : A<8/3 := by
    by_contra! h
    exact hG A (by linarith only [hD,hT,h]) (by linarith only [hlo,hC])
      (SelectedLimit_of_tendsto a ha hA)
  have hD4 : D≤4 := by linarith only [hD,hT,hLow]
  have hF4 : F 4=F D := by
    apply profile_constant_of_no_selected_open p hGap.le hD4
    exact fun x h1 h2 => hG x h1.le h2.le
  have hF : F (capR-A)=F D := by
    apply profile_constant_of_no_selected_open p hGap.le (by linarith only [hD,hT,hC,hLow])
    exact fun x h1 h2 => hG x h1.le (by linarith only [h2,hC,hLow])
  have Hrow := hrows.2
  rw [hF] at Hrow
  have hmass : (3-A)/2<F D := by linarith only [Hrow,hbad]
  by_cases hHi : 37/15≤A
  · have H := repeated_fixedWindow_endpoint_bound p n 7 (by decide) (U:=A) (V:=D)
      ht.positive (by linarith only [hD,hT,hA8]) hn hN
    rw [hz A le_rfl,sub_zero] at H
    change 7*F D≤max (targetR-7*A) (7*D-targetR) at H
    rw [max_eq_right (by linarith only [hD,hT,hA8] : targetR-7*A≤7*D-targetR)] at H
    linarith only [H,Hrow,hHi,hbad,hD,hT]
  · exact hres (lt_of_not_ge hLow) (lt_of_not_ge hHi) hmass hF4 hbad

end JSP000299.SecondCrossing
