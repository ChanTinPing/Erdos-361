import JSP000299.FifthCrossingThreeGeometry
import JSP000299.SelectedProfileEdges

open Filter Topology
namespace JSP000299
open Certificates

/-- Actual semigroup proof of the narrow three-layer exception at c=7/30. -/
theorem smallCrossing5_threeLayers_physical
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (ha : ∀ᶠ k in atTop, a k∈S k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ)))
    (hzero : ∀ t≤A, F t=0) (hA₀ : 208/97<A) (hA₁ : A<30/13)
    (hbad : 1<F 7) :
    F (7-2*A)≤1-5*A/13 := by
  let D := fifthGap A
  have he : D=(30-5*A)/4 := rfl
  obtain ⟨hm,_,hunit⟩ := realized_standard_prefix_bounds p
  have hgap := fifth_forbidden_selected p n A hn hd hN hzero hunit hbad (by linarith)
  have huv : D/2≤7-2*A := by linarith
  by_cases heq : F (7-2*A)=F (D/2)
  · exact fifth_thirdLayer_emptyHigh_bound p n hA₀.le hA₁.le (hzero A le_rfl) heq hn hN
  have hf : F (D/2)<F (7-2*A) := lt_of_le_of_ne (hm huv) (Ne.symm heq)
  obtain ⟨h,H,x,y,hh,hH,hhH,hFE,hFG,hx,hy,hX,hY⟩ :=
    exists_realized_profile_mass_edges p (u:=D/2) (v:=7-2*A) (by linarith) huv hf
  have H₁ := fifth_thirdEarly_no_selected a (show 2≤A by linarith) hh.2 ha hA hgap
    (SelectedLimit_of_tendsto x hx hX)
  have H₂ := fifth_thirdEarly_no_selected a (show 2≤A by linarith) hH.2 ha hA hgap
    (SelectedLimit_of_tendsto y hy hY)
  have hh' : 5/2≤h := by
    rcases H₁.2 with z|z
    · exact False.elim (not_lt_of_ge hh.1 z)
    · exact z.le
  exact fifth_thirdLayer_occupied_bound p hA₀.le hA₁.le (hzero A le_rfl) hgap
    hh' hhH H₂.1.le x y hx hy hX hY hFE hFG.symm

end JSP000299
