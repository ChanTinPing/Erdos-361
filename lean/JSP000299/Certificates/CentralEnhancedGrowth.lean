import JSP000299.Certificates.CentralMultiGrowth

open Filter Topology
namespace JSP000299.Certificates

local notation "C₀" => ((37:ℝ)/9)

/-- Extend the physical growth rule to a source threshold that equals the
limiting minimum. The strict-window proof is applied a little to its right;
prefix Lipschitz continuity bounds the change at the target end. -/
theorem central_multi_slice_growth_closed
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m : ℕ→ℕ) (k : ℕ) {A M t u : ℝ}
    (hA : 0<A) (hAM : A<M) (hC4 : 4*A<C₀)
    (htLo : A≤t) (huLo : A≤u) (htHi : t≤C₀-3*A) (huHi : u≤C₀-3*A)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (haS : ∀ᶠ i in atTop, a i∈S i)
    (hmin : ∀ᶠ i in atTop, ∀ x, x∈S i → 0<x → a i≤x)
    (hmax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x, x∈S i → x≤centralEarlyCap scale a i → x≤m i) :
    F t+(k:ℝ)*F u ≤ F (t+(k:ℝ)*M)-F (((k:ℝ)+1)*A) := by
  by_contra! hbad
  let δ := min ((C₀-4*A)/2)
    ((F t+(k:ℝ)*F u-(F (t+(k:ℝ)*M)-F (((k:ℝ)+1)*A)))/2)
  have hδ : 0<δ := lt_min (by linarith only [hC4]) (by linarith only [hbad])
  have hδ1 : δ≤(C₀-4*A)/2 := min_le_left _ _
  have hδ2 : δ≤(F t+(k:ℝ)*F u-(F (t+(k:ℝ)*M)-F (((k:ℝ)+1)*A)))/2 :=
    min_le_right _ _
  let t' := max t (A+δ)
  let u' := max u (A+δ)
  have hAT : A<t' := (by linarith only [hδ] : A<A+δ).trans_le (le_max_right _ _)
  have hAU : A<u' := (by linarith only [hδ] : A<A+δ).trans_le (le_max_right _ _)
  have hcap : A+δ≤C₀-3*A := by linarith only [hδ1,hC4]
  have hTopT : t'≤C₀-3*A := max_le htHi hcap
  have hTopU : u'≤C₀-3*A := max_le huHi hcap
  have ht' : t≤t' := le_max_left _ _
  have hu' : u≤u' := le_max_left _ _
  have hsmall : t'≤t+δ := max_le (by linarith only [hδ]) (by linarith only [htLo])
  have H := central_multi_slice_growth p a m k hA hAM (by linarith only [hC4,hA])
    hAT hAU hTopT hTopU ha hm haS hmin hmax
  obtain ⟨hmono,_,hunit⟩ := realized_standard_prefix_bounds p
  have h1 := hmono ht'
  have h2 := mul_le_mul_of_nonneg_left (hmono hu') (show 0≤(k:ℝ) by positivity)
  have h3 := hunit (t+(k:ℝ)*M) (t'+(k:ℝ)*M) (by linarith only [ht'])
  linarith only [hδ2,hbad,H,h1,h2,h3,hsmall]

end JSP000299.Certificates
