import JSP000299.Certificates.LastCrossingThreeMiddleAssembly
import JSP000299.Certificates.LastCrossingThreeMiddleCover

open Filter Topology
namespace JSP000299.Certificates

/-- The remaining three-layer band for c=37/84, with all physical rows
and exact rational certificates checked in the Lean kernel. -/
theorem lastCrossing_three_middle
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 ((28:ℝ)/3)))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hLo : 10/9≤A) (hHi : A≤4/3) :
    F (37/9)≤1 :=
  lastCrossing_three_middle_of_cover LastCrossingThreeBoxes.broadCover p n a A hn hd ha hN hA hz hLo hHi

#print axioms lastCrossing_three_middle
end JSP000299.Certificates
