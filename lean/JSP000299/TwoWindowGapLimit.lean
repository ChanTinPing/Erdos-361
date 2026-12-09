import JSP000299.SelectedProfileEdges
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299
open Certificates

/-- The real profile mass below V in a semigroup with a physical gap
[D,2U]. Selected points x≤V have both x+A and 2x selected, so they survive in
two windows. If the high window carries mass its two actual support edges
exclude an overlapping pair of low intervals. If it does not carry mass,
apply the prescribed repeated fold endpoint bound to the one low window.
This is uniform in the cap and target constants. -/
theorem twoWindow_gap_mass_upper
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (k : ℕ) (hk : 2≤k)
    {A D U V N : ℝ} (hA0 : 0<A) (hlo : A≤D/2) (hhi : D/2≤V)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hz : F A=0)
    (hgap : ∀ z, D≤z→z≤2*U→¬SelectedLimit S scale z)
    (hVA : V+A≤2*U) (hDU : D≤2*U) (hOL : 2*D≤A+3*U) :
    F V≤max (max (N-(k:ℝ)*A) ((k:ℝ)*(D/2)-N)/(k:ℝ)) (D-A-U) := by
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  by_cases hEq : F V=F (D/2)
  · rw [hEq]
    have H := repeated_fixedWindow_endpoint_bound p n k hk (U:=A) (V:=D/2) hA0 hlo hn hN
    rw [hz,sub_zero] at H
    have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    apply le_trans _ (le_max_left _ _)
    exact (le_div_iff₀ hkR).2 (by simpa only [mul_comm (F (D/2)) _] using H)
  have hF : F (D/2)<F V := lt_of_le_of_ne (hm hhi) (Ne.symm hEq)
  obtain ⟨h,H,x,y,hh,hH,hhH,hFE,hFG,hx,hy,hX,hY⟩ :=
    exists_realized_profile_mass_edges p (u:=D/2) (v:=V) (by linarith) hhi hF
  have selectedEdge (q : ℝ) (hq : q∈Set.Icc (D/2) V) (hq' : SelectedLimit S scale q) :
      U<q ∧ q<D-A := by
    constructor
    · by_contra! h
      exact hgap (2*q) (by have H := hq.1; linarith) (by linarith) hq'.twice
    · by_contra! h
      exact hgap (q+A) (by linarith) (by have H := hq.2; linarith) (hq'.add_sequence a ha hA)
  have hL := selectedEdge h hh (SelectedLimit_of_tendsto x hx hX)
  have hR := selectedEdge H hH (SelectedLimit_of_tendsto y hy hY)
  have hlef : A≤D-H := by linarith only [hR.2]
  have hmin : D-H≤min (D/2) (2*U-h) := le_min (by linarith only [hR.1,hDU])
    (by linarith only [hhH,hDU])
  have hplateau : F (min (D/2) (2*U-h))=F (D-H) := by
    apply profile_constant_of_no_selected_open p (by linarith) hmin
    intro b hb₁ hb₂ hsel
    have hb₃ := hb₂.trans_le (min_le_right (D/2) (2*U-h))
    by_cases hb : b≤2*U-H
    · exact hgap (b+H) (by linarith) (by linarith) (hsel.add_sequence y hy hY)
    · have hov : D-h≤2*U-H := by linarith only [hR.2,hL.1,hOL]
      exact hgap (b+h) (by linarith) (by linarith) (hsel.add_sequence x hx hX)
  have hbottom := hu A (D-H) hlef
  rw [hz,sub_zero] at hbottom
  have htop := hu h H hhH
  have hfill := hu (min (D/2) (2*U-h)) (D/2) (min_le_left _ _)
  rw [hplateau] at hfill
  apply le_trans _ (le_max_right _ _)
  by_cases he : D/2≤2*U-h
  · rw [min_eq_left he] at hfill
    linarith only [hfill,hbottom,htop,hFE,hFG,hL.1]
  · rw [min_eq_right (le_of_not_ge he)] at hfill
    linarith only [hfill,hbottom,htop,hFE,hFG,hDU]

end JSP000299
