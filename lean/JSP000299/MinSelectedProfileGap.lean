import JSP000299.LevWindowExtract
import JSP000299.SelectedSupport

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

/-- If an actual fixed closed physical window has positive limiting mass,
its genuine minimum has a convergent subsequence. Before that limiting
minimum the continuous profile is constant in the same window. -/
theorem exists_selected_first_profile_gap
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) {U V : ℝ}
    (hU : 0<U) (hUV : U≤V) (hF : F U<F V) :
    ∃ b, U≤b ∧ b≤V ∧ F b=F U ∧ SelectedLimit S r b := by
  have hUV' : U<V := by
    by_contra! H
    exact hF.not_ge ((realized_standard_prefix_bounds p).1 H)
  obtain ⟨φ,a,c,b,B,g,k,hφ,hb,hB,hg,hk,hspan,hat,hct,_,hsource⟩ :=
    exists_realized_lev_internal_window p hU hUV' hF
  have hB0 : b≤V := by
    have HH : 0≤(g:ℝ)*(k:ℝ)*(F V-F U) := by positivity
    linarith only [hspan,HH,hB]
  refine ⟨b,hb,hB0,?_,⟨φ,a,hφ,hsource.mono (fun _ H => H.included _ H.min_mem),hat⟩⟩
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  let l (i : ℕ) := ⌊U*r₁ i⌋₊
  let v (i : ℕ) := ⌊V*r₁ i⌋₊
  let Q (i : ℕ) := (Finset.Icc (l i) (v i)).filter (·∈S₁ i)
  change ∀ᶠ i in atTop, LevProfileSection (S₁ i) (Q i) (a i) (c i) g k at hsource
  have p₁ := RealizedPrefixLimit_on_subsequence p hφ
  apply profile_constant_of_no_selected_open p₁ hU.le hb
  intro x hUx hxb
  rintro ⟨ψ,y,hψ,hys,hy⟩
  have hψ' := hψ.tendsto_atTop
  have hlt := tendsto_floor_mul_div r₁ p₁.scaleTop U hU.le
  have hvt := tendsto_floor_mul_div r₁ p₁.scaleTop V (hU.le.trans hUV)
  have HL := (hlt.comp hψ').eventually_lt hy hUx
  have HV := hy.eventually_lt (hvt.comp hψ') (hxb.trans_le hB0)
  have HA := hy.eventually_lt (hat.comp hψ') hxb
  have FF : ∀ᶠ i in (atTop : Filter ℕ), False := by
    filter_upwards [HL,HV,HA,hys,hψ'.eventually hsource,
      hψ'.eventually (p₁.scaleTop.eventually (eventually_gt_atTop (0:ℝ)))]
      with i hl hv hya hmem hp hr
    have hl' : l (ψ i)≤y i := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hl).le
    have hv' : y i≤v (ψ i) := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hv).le
    have hya' : y i<a (ψ i) := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hr).mp hya
    have hm : y i∈Q (ψ i) := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl',hv'⟩,hmem⟩
    exact hya'.not_ge (Finset.mem_Icc.mp (hp.bounds hm)).1
  exact FF.exists.choose_spec

end JSP000299
