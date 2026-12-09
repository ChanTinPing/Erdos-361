import JSP000299.SmallCapSingleLayer
import JSP000299.SelectedSupport

open Filter Topology
namespace JSP000299
open Certificates

/-- A candidate limiting actual modulus satisfies the clipped k-layer
test when (k−1)b≥N−kA. If that test would close the target cap bound, the
entire interval of such moduli is absent from physical selected limits. -/
theorem no_selectedLimit_of_adjustable_cap_test
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ→ℕ) (k : ℕ) (hk : 0<k)
    {N C A b : ℝ} (hN0 : 0≤N) (hC0 : 0≤C) (hC : C-N/(k:ℝ)≤1)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hz : ∀ t≤A, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F C) (hb : 0<b) (hbK : b≤(k:ℝ))
    (hfit : N-(k:ℝ)*A≤((k:ℝ)-1)*b) :
    ¬SelectedLimit S scale b := by
  rintro ⟨φ,x,hφ,hx,hlim⟩
  have Hφ := hφ.tendsto_atTop
  have pp := RealizedPrefixLimit_on_subsequence p hφ
  have htrue := certificate_trueAperyModulus_of_prefixLimit pp (n ∘ φ) x hb
    (Hφ.eventually hn) (fun d hd' => Hφ.eventually (hd d hd')) hx (hN.comp Hφ) hlim
  have H := adjustable_singleLayer_bound F N C A b k hk hN0 hC0 htrue hz hu
    (Or.inr (by linarith only [hfit]))
  have hB : b/(k:ℝ)≤1 := (div_le_iff₀ (by exact_mod_cast hk)).2
    (by simpa only [one_mul] using hbK)
  exact not_lt_of_ge (H.trans (max_le hB hC)) hbad

end JSP000299
