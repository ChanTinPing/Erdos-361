import JSP000299.S8.ThreeLayerDispatcher
import JSP000299.S8.ThreeLayerBoxCheck

open Filter Topology
namespace JSP000299.S8
open Certificates ThreeLayerBoxes

/-- All three layers, with the true high-top rectangles checked by exact
rational certificates and their physical row semantics in Lean. -/
theorem threeLayers_score_of_boxCover
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hAcap : 3*A≤capR) (hAtail : capR≤4*A)
    (low_boxes : Covered false ⟨84,98,102,134,158⟩)
    (middle_boxes : Covered true ⟨84,102,106,134,150⟩) : F capR≤1 := by
  apply threeLayers_score_of_certificates p n a A hn hdiv ha hN hA hT hAcap hAtail
  intro B h0 h1 hB side
  obtain ⟨hm,hpos,hlip⟩ := realized_standard_prefix_bounds p
  have hz := realized_prefix_vanish_to_least p a
    (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hg := hB.earlyTop
  change B≤(59:ℝ)/14-2*A at hg
  rcases side with ⟨hAl,hBl⟩|⟨hAl,hAu,hBl,hBu⟩
  · refine low_boxes ?_ hBl ⟨hm,hlip,hpos,hz,hB,by simp,by simp⟩
    norm_num [Rect.contains,Rect.a0,Rect.a1,Rect.b0,Rect.b1,Rect.q]
    exact ⟨h0,hAl,by linarith only [hBl],by linarith only [hg,h0]⟩
  · by_contra! hbad
    have hG1 : F 3 = F (gapD A) := by
      apply profile_constant_of_no_selected_open p
      · unfold gapD; linarith only [h1]
      · unfold gapD; linarith only [hAl]
      · intro b hb1 hb2
        exact no_selected_gapD p n A hn hdiv hN hz hAcap hbad b hb1.le hb2.le
    have hG2 : F (A+8/21)=F (3/2) := by
      apply profile_constant_of_no_selected_open p (by norm_num)
      · linarith only [hAl]
      · intro b hb1 hb2
        exact no_selected_middle_early p n A hn hdiv hN hT hz hAl h1 hbad b hb1.le hb2.le
    have hR : (⟨84,102,106,134,150⟩ : Rect).contains A B := by
      norm_num [Rect.contains,Rect.a0,Rect.a1,Rect.b0,Rect.b1,Rect.q]
      exact ⟨hAl,by linarith only [hAu],by linarith only [hAl,hBl],by linarith only [hAl,hg]⟩
    exact not_lt_of_ge (middle_boxes hR ⟨hAu,hBl,hBu⟩
      ⟨hm,hlip,hpos,hz,hB,fun _ => hG1,fun _ => hG2⟩) hbad

end JSP000299.S8


