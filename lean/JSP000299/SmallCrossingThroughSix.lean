import JSP000299.SmallCrossingExceptions67
import JSP000299.SmallCrossingOriginal

open Filter Topology
namespace JSP000299
open Certificates

/-- Realized upper bound at every small crossing with m ≥ 6. The only
non-uniform pieces are the two-layer certificates for m=6 and m=7. -/
theorem smallCrossing_realized_upper_m6
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) (m : ℕ) (hm : 6 ≤ m) {A : ℝ}
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop, d ∣ n k)
    (hactual : ∀ᶠ i in atTop, 0 < a i ∧ a i ∈ S i ∧ ∀ x ∈ S i, 0 < x → a i ≤ x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))))
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A)) :
    F ((m : ℝ)+2) ≤ 1 := by
  apply smallCrossing_realized_upper_from_exceptional p n a m (by omega) hn hdeep hactual hN hA
  intro L hL hOrd hlo hhi
  have hLm : L=2 := by
    by_contra! hne
    exact hOrd (Or.inr (Or.inl ⟨hm,by omega⟩))
  subst L
  have hM : (6:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : 8 ≤ 3*A := by norm_num at hhi; linarith
  have hApos : 0 < A := by linarith
  have htrue := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hdeep
    (hactual.mono (fun _ H => H.2.1)) hN hA
  have hzero := realized_prefix_vanish_to_least p a
    (hactual.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  obtain ⟨hmono,_,hunit⟩ := realized_standard_prefix_bounds p
  have hm8 : ¬8 ≤ m := fun h => hOrd (Or.inl h)
  rcases (show m=6 ∨ m=7 by omega) with h|h
  · subst m
    norm_num at hN htrue hlo ⊢
    exact smallCrossing6_twoLayers p n A hn hdeep hN htrue hzero hmono hunit hc hlo
  · subst m
    norm_num at hN htrue hlo hhi ⊢
    exact smallCrossing7_twoLayers p n A hn hN htrue hzero (by linarith) hlo

/-- Original liminf at every small crossing except the separately treated
crossing m=5. No restricted arity, residue class, or profile is assumed in
the conclusion. -/
theorem liminf_density_smallCrossCap_m6 (m : ℕ) (hm : 6 ≤ m) :
    Filter.liminf (density (smallCrossCap m)) atTop = benchmark (smallCrossCap m) := by
  rw [benchmark_smallCrossCap m (by omega)]
  apply liminf_density_eq_of_profile_upper_and_lower (smallCrossCap_pos m (by omega))
    ((smallCrossCap_le_quarter m (by omega)).trans (by norm_num))
  · apply smallCrossing_profile_upper_from_realized m (by omega)
    intro S scale F p n a A hn hd ha hN hA
    exact smallCrossing_realized_upper_m6 p n a m hm hn hd ha hN hA
  · exact eventually_density_lower_at_smallCrossCap m (by omega)

end JSP000299
