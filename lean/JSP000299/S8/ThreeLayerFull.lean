import JSP000299.S8.ThreeLayerCoverBridge
import JSP000299.S8.ThreeLayerBoxCover

open Filter Topology
namespace JSP000299.S8
open Certificates ThreeLayerBoxes

/-- All three layers, with the true high-top rectangles checked by exact
rational certificates and their physical row semantics in Lean. -/
theorem threeLayers_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hAtail : capR≤4*A) (hAcap : 3*A≤capR) : F capR≤1 :=
  threeLayers_score_of_boxCover p n a A hn hdiv ha hN hA hT hAcap hAtail low_boxes middle_boxes

end JSP000299.S8

#print axioms JSP000299.S8.threeLayers_score
