import JSP000299.LevPhysicalLimit
import Mathlib.Order.Filter.Finite

open Filter Topology

namespace JSP000299

/-- The exact canonical anti-density for a genuine interval section. -/
def levKappa (P : Finset ℕ) (a b : ℕ) : ℕ :=
  ((b-a)/levStep P a-1)/(P.card-2)

/-- Positive cardinality controls the true step and anti-density together.
This bound is on actual finite values, not a comparison of their limits. -/
theorem lev_step_kappa_product_le (P : Finset ℕ) {a b : ℕ}
    (hP : P ⊆ Finset.Icc a b) (ha : a ∈ P) (hb : b ∈ P) (hab : a < b) (hp : 3 ≤ P.card) :
    0 < levStep P a ∧ 0 < levKappa P a b ∧
      (levStep P a * levKappa P a b) * (P.card-2) ≤ b-a := by
  let g := levStep P a
  let A := levNormalized P a
  let l := (b-a)/g
  obtain ⟨hg, _, hcard, hnorm, _, _, _, _⟩ := lev_normalize_finite P hP ha hb hab
  change A.card = P.card at hcard
  have hc : P.card ≤ l+1 := by
    rw [← hcard]
    simpa [Nat.card_Icc] using Finset.card_le_card hnorm
  obtain ⟨hk,hκl,_⟩ := levCanonicalKappa_pos_and_bounds (p:=P.card) (l:=l) hp hc
  have hgspan : g*l = b-a := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
  change 0 < g ∧ 0 < (l-1)/(P.card-2) ∧ (g*((l-1)/(P.card-2)))*(P.card-2) ≤ b-a
  refine ⟨hg, hk, ?_⟩
  rw [Nat.mul_assoc, ← hgspan]
  exact Nat.mul_le_mul_left _ (by omega)

/-- If the actual section has positive limiting normalized mass, its step and
anti-density can be made constant on a further subsequence. This justifies
applying the fixed-parameter physical-band exclusion rather than replacing
the integer anti-density by an unproved real floor limit at a discontinuity. -/
theorem exists_const_lev_parameters_subsequence
    (P : ℕ → Finset ℕ) (a b : ℕ → ℕ) (scale : ℕ → ℝ) {B p : ℝ}
    (hscale : Tendsto scale atTop atTop) (hp : 0 < p)
    (hB : Tendsto (fun i => (b i : ℝ)/scale i) atTop (𝓝 B))
    (hcard : Tendsto (fun i => ((P i).card : ℝ)/scale i) atTop (𝓝 p))
    (hsource : ∀ᶠ i in atTop, P i ⊆ Finset.Icc (a i) (b i) ∧
      a i ∈ P i ∧ b i ∈ P i ∧ a i < b i ∧ 3 ≤ (P i).card) :
    ∃ (φ : ℕ → ℕ) (g κ : ℕ), StrictMono φ ∧ 0 < g ∧ 0 < κ ∧
      ∀ i, levStep (P (φ i)) (a (φ i)) = g ∧ levKappa (P (φ i)) (a (φ i)) (b (φ i)) = κ := by
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
  have ht : Tendsto (fun i => (((P i).card-2 : ℕ) : ℝ)/scale i) atTop (𝓝 p) := by
    have H := hcard.sub (hinv.const_mul 2)
    simp only [mul_zero, sub_zero] at H
    apply H.congr'
    filter_upwards [hsource] with i hi
    rw [Nat.cast_sub (show 2 ≤ (P i).card by have h := hi.2.2.2.2; omega), Nat.cast_ofNat,
      sub_div, mul_one_div]
  obtain ⟨K,hK⟩ := exists_nat_gt (B/p)
  have hBK : B < (K : ℝ)*p := (div_lt_iff₀ hp).mp hK
  let box : Finset (ℕ × ℕ) := (Finset.Icc 1 K).product (Finset.Icc 1 K)
  let pair (i : ℕ) : ℕ × ℕ := (levStep (P i) (a i), levKappa (P i) (a i) (b i))
  have hfinite : ∀ᶠ i in atTop, pair i ∈ box := by
    filter_upwards [hsource, hB.eventually_lt (ht.const_mul (K:ℝ)) hBK,
      hscale.eventually (eventually_gt_atTop (0:ℝ))] with i hi hic his
    let g := levStep (P i) (a i)
    let k := levKappa (P i) (a i) (b i)
    let t := (P i).card-2
    obtain ⟨hg,hκ,hprod⟩ := lev_step_kappa_product_le (P i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    change 0 < g at hg
    change 0 < k at hκ
    change (g*k)*t ≤ b i-a i at hprod
    change (b i : ℝ)/scale i < (K : ℝ)*((t : ℝ)/scale i) at hic
    have hcR : (b i : ℝ) < (K : ℝ)*(t : ℝ) := by
      apply (div_lt_div_iff_of_pos_right his).mp
      simpa only [mul_div_assoc] using hic
    have hcN : b i < K*t := by exact_mod_cast hcR
    have hprodK : g*k ≤ K := by
      by_contra! h
      have hh := Nat.mul_le_mul_right t h.le
      omega
    have hgK : g ≤ K := (show g ≤ g*k from by
      simpa using Nat.mul_le_mul_left g (show 1 ≤ k by omega)).trans hprodK
    have hκK : k ≤ K := (show k ≤ g*k from by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ g by omega)).trans hprodK
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg,hgK⟩, Finset.mem_Icc.mpr ⟨hκ,hκK⟩⟩
  have hf : ∃ᶠ i in atTop, ∃ z ∈ box, pair i = z :=
    hfinite.frequently.mono (fun i hi => ⟨pair i,hi,rfl⟩)
  obtain ⟨⟨g,κ⟩, hz, hzfreq⟩ := (frequently_exists_finset box).mp hf
  have hg := (Finset.mem_Icc.mp (Finset.mem_product.mp hz).1).1
  have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hz).2).1
  obtain ⟨φ,hφ,hφpair⟩ := extraction_of_frequently_atTop hzfreq
  refine ⟨φ,g,κ,hφ,hg,hk,fun i => ⟨?_,?_⟩⟩
  · exact congrArg Prod.fst (hφpair i)
  · exact congrArg Prod.snd (hφpair i)

end JSP000299
