import JSP000299.AperyLimitRows
import JSP000299.Certificates.CentralRules

open Filter Topology

namespace JSP000299

/-- A real-modulus premise in the central certificates follows from actual
semigroup membership along the source sequence and deep divisibility. -/
theorem certificate_trueAperyModulus_of_prefixLimit
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) {N b : ℝ} (hb : 0 < b)
    (hn : ∀ᶠ i in atTop, n i ∉ S i)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, d ∣ n i)
    (hmem : ∀ᶠ i in atTop, a i ∈ S i)
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (ha : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 b)) :
    Certificates.TrueAperyModulus F N b := by
  have hapos : ∀ᶠ i in atTop, 0 < a i := by
    filter_upwards [hp.scaleTop.eventually (eventually_gt_atTop (0:ℝ)),
      ha.eventually (lt_mem_nhds hb)] with i hi hia
    by_contra! hzero
    have hz : a i = 0 := Nat.eq_zero_of_le_zero hzero
    simpa only [hz, Nat.cast_zero, zero_div, lt_self_iff_false] using hia
  have r := realized_apery_rules_of_prefixLimit hp n a hb hn hdeep hapos hmem hN ha
  exact ⟨r.positive, r.monotone, r.capacity, r.targetWindow⟩

/-- Every nonzero nonnegative integer combination of two genuine generators
provides an actual modulus, at the precise real combination required by the
certificate interface. No bound on i, j is imposed outside a fixed row. -/
theorem certificate_trueAperyModulus_combination
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (n a m : ℕ → ℕ) {N A M : ℝ}
    (hA : 0 < A) (hM : 0 < M)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hN : Tendsto (fun k => (n k : ℝ)/scale k) atTop (𝓝 N))
    (ha : Tendsto (fun k => (a k : ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k : ℝ)/scale k) atTop (𝓝 M)) :
    ∀ i j : ℕ, 0 < i+j → Certificates.TrueAperyModulus F N ((i : ℝ)*A+(j : ℝ)*M) := by
  intro i j hij
  let a' (k : ℕ) := i*a k+j*m k
  have hBpos : 0 < (i : ℝ)*A+(j : ℝ)*M := by
    by_cases hi : 0 < i
    · have hpos : 0 < (i : ℝ) := by exact_mod_cast hi
      positivity
    · have hj : 0 < j := by omega
      have hpos : 0 < (j : ℝ) := by exact_mod_cast hj
      positivity
  have hBmem : ∀ᶠ k in atTop, a' k ∈ S k := by
    filter_upwards [hamem,hmmem] with k hak hmk
    simpa only [a', Nat.nsmul_eq_mul] using ((S k).add_mem ((S k).nsmul_mem hak i) ((S k).nsmul_mem hmk j))
  have hBscale : Tendsto (fun k => (a' k : ℝ)/scale k) atTop
      (𝓝 ((i : ℝ)*A+(j : ℝ)*M)) := by
    simpa only [a', Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using
      (ha.const_mul (i : ℝ)).add (hm.const_mul (j : ℝ))
  exact certificate_trueAperyModulus_of_prefixLimit hp n a' hBpos hn hdeep hBmem hN hBscale

end JSP000299
