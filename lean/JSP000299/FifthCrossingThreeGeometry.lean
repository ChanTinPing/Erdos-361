import JSP000299.SmallCrossingFiveProfile
import JSP000299.SelectedSupport

open Filter Topology
namespace JSP000299
open Certificates

/-- The concrete fifth-crossing gap excludes every selected
subsequential physical point, including a gap endpoint. -/
theorem fifth_forbidden_selected
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ)))
    (hzero : ∀ t≤A, F t=0) (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F 7) (hA' : A≤7/2) (b : ℝ) (hD : fifthGap A≤b) (hb : b≤5) :
    ¬SelectedLimit S scale b := by
  rintro ⟨φ,x,hφ,hx,hlim⟩
  have H := hφ.tendsto_atTop
  have hp := RealizedPrefixLimit_on_subsequence p hφ
  have hB : 0<b := by unfold fifthGap at hD; linarith
  exact smallCrossing_no_selected_gap hp (n ∘ φ) x 5 A (by decide)
    (H.eventually hn) (fun d hd' => H.eventually (hd d hd'))
    (by norm_num; exact hN.comp H) hzero hunit (by norm_num; exact hbad) b hB hx hlim
    (by norm_num; exact hb) (by norm_num; unfold fifthGap at hD; linarith)

/-- The third early band can carry mass only in its two separated windows. -/
theorem fifth_thirdEarly_no_selected
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} (a : ℕ→ℕ) {A b : ℝ}
    (hA : 2≤A) (hx : b≤7-2*A)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (halim : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hgap : ∀ z, fifthGap A≤z→z≤5→¬SelectedLimit S scale z)
    (hb : SelectedLimit S scale b) :
    b < fifthGap A-A ∧ (b < fifthGap A/2 ∨ 5/2 < b) := by
  constructor
  · by_contra! h
    exact hgap (b+A) (by linarith) (by linarith) (hb.add_sequence a ha halim)
  · by_contra! h
    exact hgap (2*b) (by linarith only [h.1]) (by linarith only [h.2]) hb.twice

/-- Exact overlap/endpoint accounting for the high-occupied three-layer
case. The hypotheses on h,H are measured at actual selected limits on the
same subsequence; their sum-translated forbidden windows are both used. -/
theorem fifth_thirdLayer_occupied_bound
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) {A h H : ℝ} (hA₀ : 208/97≤A) (hA₁ : A≤30/13)
    (hzero : F A=0)
    (hgap : ∀ z, fifthGap A≤z→z≤5→¬SelectedLimit S scale z)
    (h₀ : 5/2≤h) (h₁ : h≤H) (h₂ : H≤fifthGap A-A)
    (hL : ℕ→ℕ) (hR : ℕ→ℕ)
    (hLsel : ∀ᶠ i in atTop, hL i∈S i) (hRsel : ∀ᶠ i in atTop, hR i∈S i)
    (hLlim : Tendsto (fun i => (hL i:ℝ)/scale i) atTop (𝓝 h))
    (hRlim : Tendsto (fun i => (hR i:ℝ)/scale i) atTop (𝓝 H))
    (hbelow : F h=F (fifthGap A/2)) (habove : F (7-2*A)=F H) :
    F (7-2*A) ≤ 1-5*A/13 := by
  let D := fifthGap A
  have heq : D=(30-5*A)/4 := rfl
  obtain ⟨hm,_,hunit⟩ := realized_standard_prefix_bounds p
  have hlef : A≤D-H := by linarith
  have hmin : D-H≤min (D/2) (5-h) := le_min (by linarith) (by linarith)
  have hplateau : F (min (D/2) (5-h))=F (D-H) := by
    apply profile_constant_of_no_selected_open p (by linarith) hmin
    intro b hb₁ hb₂ hs
    have hb₃ := hb₂.trans_le (min_le_right (D/2) (5-h))
    by_cases hb : b≤5-H
    · exact hgap (b+H) (by linarith) (by linarith) (hs.add_sequence hR hRsel hRlim)
    · have hOL : D-h≤5-H := by linarith only [h₂,h₀,heq,hA₀]
      exact hgap (b+h) (by linarith) (by linarith) (hs.add_sequence hL hLsel hLlim)
  have hbottom := hunit A (D-H) hlef
  rw [hzero] at hbottom
  have htop := hunit h H h₁
  have hfill := hunit (min (D/2) (5-h)) (D/2) (min_le_left _ _)
  rw [hplateau] at hfill
  change F h=F (D/2) at hbelow
  by_cases hh : D/2≤5-h
  · rw [min_eq_left hh] at hfill
    linarith only [hfill,hbelow,htop,habove,hbottom,h₀,heq,hA₀]
  · rw [min_eq_right (le_of_not_ge hh)] at hfill
    have HD : D≤5 := by linarith
    linarith only [hfill,hbelow,htop,habove,hbottom,h₀,heq,hA₀,HD]

/-- In the absence of high mass, the real thirteen-fold endpoint bound
closes the third-layer residual without any sparse interval argument. -/
theorem fifth_thirdLayer_emptyHigh_bound
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ→ℕ) {A : ℝ}
    (hA₀ : 208/97≤A) (hA₁ : A≤30/13)
    (hzero : F A=0) (hhigh : F (7-2*A)=F (fifthGap A/2))
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ))) :
    F (7-2*A) ≤ 1-5*A/13 := by
  let D := fifthGap A
  have heq : D=(30-5*A)/4 := rfl
  have HR := repeated_fixedWindow_endpoint_bound p n 13 (by decide) (U:=A) (V:=D/2)
    (by linarith) (by linarith) hn hN
  rw [hzero,sub_zero] at HR
  change 13*F (D/2)≤max (30-13*A) (13*(D/2)-30) at HR
  rw [max_eq_left (show 13*(D/2)-30≤30-13*A by linarith)] at HR
  change F (7-2*A)=F (D/2) at hhigh
  linarith only [HR,hhigh,hA₀]

end JSP000299
