import JSP000299.S8.ThreeLayerBoxInputs
import JSP000299.S8.ThreeLayerOrdinary
import JSP000299.S8.ThreeLayerPhaseScore

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- Complete three-layer partition with explicit remaining proof
interfaces. Together the analytic cases, including the eight-phase
interval, leave only the boxes with a genuine high early endpoint. -/
theorem threeLayers_score_of_certificates
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hAcap : 3*A≤capR) (hAtail : capR≤4*A)
    (hBoxes : ∀ B, 7/6≤A → A≤62/49 → ThreeLayerBoxInputs F A B →
      ((A≤17/14 ∧ 8/5<B) ∨ (17/14≤A ∧ A<79/63 ∧ A+8/21<B ∧ B<gapD A-A)) → F capR≤1) :
    F capR≤1 := by
  by_cases hsmall : A≤10/9
  · have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
    exact threeLayers_lower_simple_score F A hT hz hAtail hAcap hsmall
  by_cases hphase : A≤7/6
  · have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
    exact threeLayers_phase_score p a A (ha.mono (fun _ H => H.2.1)) hA hz hT
      (le_of_not_ge hsmall) hphase hAtail
  by_cases hhigh : 62/49≤A
  · exact threeLayers_high_score p n a A hn hdiv ha hN hA hT hAcap hAtail hhigh
  by_contra! hbad
  have h0 : 7/6≤A := le_of_not_ge hphase
  have h1 : A≤62/49 := le_of_not_ge hhigh
  obtain ⟨B,hB,hside⟩ :=
    exists_threeLayer_boxInputs p n a A hn hdiv ha hN hA hT hAcap hAtail h0 h1 hbad
  exact not_lt_of_ge (hBoxes B h0 h1 hB hside) hbad

end JSP000299.S8
