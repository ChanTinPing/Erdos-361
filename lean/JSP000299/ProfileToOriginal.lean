import JSP000299.PrefixCompactness
import JSP000299.SemigroupRealization
import JSP000299.LimitInterface
import JSP000299.RegularCap

open Filter Topology
open scoped Classical

namespace JSP000299
open Erdos361.Statement

/-- The exact class of limiting profiles on deeply divisible targets that is
enough for upper bounds in the original problem. The normalization is by the
target itself. Rescaling to any fixed positive rational grid preserves it. -/
def DeepSemigroupProfile (F : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (S : ℕ → AddSubmonoid ℕ),
    DeeplyDivisible n ∧
    (∀ᶠ k in atTop, n k ∉ S k ∧ ∀ x, n k < x → x ∈ S k) ∧
    RealizedPrefixLimit S (fun k => (n k : ℝ)) F

private theorem positive_prefix_card_le_closed (S : AddSubmonoid ℕ) (M : ℕ) :
    ((Finset.Icc 1 M).filter (· ∈ S)).card ≤ (closedPrefix S M).card := by
  classical
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxx, hxS⟩ := Finset.mem_filter.mp hx
  have hxu := (Finset.mem_Icc.mp hxx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxu⟩, hxS⟩

/-- A bound on every genuine deeply-divisible semigroup profile gives the
eventual upper bound for the original distinct-subset extremum. The proof
chooses true maximizers on a bad subsequence, extracts a convergent profile
and applies the uniform Roth reduction without assuming convergence a priori. -/
theorem eventually_density_le_of_profile_upper {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hupper : ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F c ≤ B)
    (u : ℕ → ℕ) (hu : DeeplyDivisible u) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, density c (u k) ≤ B+ε := by
  classical
  by_contra h
  have hfreq : ∃ᶠ k in atTop, B+ε < density c (u k) := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let n := u ∘ ψ
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hn : DeeplyDivisible n := ⟨hu.1.comp hψtop, fun d hd => hψtop.eventually (hu.2 d hd)⟩
  let M (z : ℕ) : ℕ := ⌊c * (z : ℝ)⌋₊
  have hmax (k : ℕ) : ∃ S : AddSubmonoid ℕ, 0 < n k →
      n k ∉ S ∧ (∀ x, n k < x → x ∈ S) ∧
      ((Finset.Icc 1 (M (n k))).filter (· ∈ S)).card = repeatExtremum (M (n k)) (n k) := by
    by_cases hk : 0 < n k
    · obtain ⟨S,hS,hCS,hEq⟩ := exists_cofinite_maximizer (M:=M (n k)) hk
      exact ⟨S,fun _ => ⟨hS,hCS,hEq⟩⟩
    · exact ⟨⊥,fun hK => (hk hK).elim⟩
  choose S hS using hmax
  have hscale : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn.1
  obtain ⟨φ,hφ,F,hF⟩ := exists_realizedPrefixLimit_subsequence S (fun i => (n i : ℝ)) hscale
  let v := n ∘ φ
  let Q := S ∘ φ
  have hF' : RealizedPrefixLimit Q (fun i => (v i : ℝ)) F := hF
  have htop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hv : DeeplyDivisible v :=
    ⟨hn.1.comp htop, fun d hd => htop.eventually (hn.2 d hd)⟩
  have hvpos := hv.1.eventually (eventually_gt_atTop (0:ℕ))
  have hfrob : ∀ᶠ k in atTop, v k ∉ Q k ∧ ∀ x, v k < x → x ∈ Q k :=
    hvpos.mono (fun k hk => ⟨(hS (φ k) hk).1,(hS (φ k) hk).2.1⟩)
  have hbound := hupper F ⟨v,Q,hv,hfrob,hF'⟩
  have htarget : Tendsto (fun i => (M (v i) : ℝ)/(v i : ℝ)) atTop (𝓝 c) :=
    tendsto_floor_mul_div _ hF'.scaleTop c hc.le
  have hcount := hF'.moving (fun i => M (v i)) c htarget
  obtain ⟨N,hN⟩ := uniform_distinct_to_repeat (ε/2) (by positivity)
  have hlow : ∀ᶠ i in atTop, B+ε/2 ≤
      ((closedPrefix (Q i) (M (v i))).card : ℝ)/(v i : ℝ) := by
    filter_upwards [hvpos, hv.1.eventually (eventually_ge_atTop N)] with i hi hiN
    have hivi : 0 < (v i : ℝ) := by exact_mod_cast hi
    have hcap : M (v i) ≤ v i := Nat.floor_le_of_le (by
      have hg := mul_le_mul_of_nonneg_right hc1 hivi.le
      simpa only [one_mul] using hg)
    have hδ := hN (v i) hiN (M (v i)) hcap
    have hcard := positive_prefix_card_le_closed (Q i) (M (v i))
    have hScard : ((Finset.Icc 1 (M (v i))).filter (· ∈ Q i)).card =
        repeatExtremum (M (v i)) (v i) := (hS (φ i) hi).2.2
    rw [hScard] at hcard
    have hcard' : (repeatExtremum (M (v i)) (v i) : ℝ) ≤
        ((closedPrefix (Q i) (M (v i))).card : ℝ) := by exact_mod_cast hcard
    have hup : density c (v i) ≤
        ((closedPrefix (Q i) (M (v i))).card : ℝ)/(v i : ℝ)+ε/2 := by
      change (extremum (M (v i)) (v i) : ℝ)/(v i : ℝ) ≤ _
      apply (div_le_iff₀ hivi).mpr
      rw [add_mul, div_mul_cancel₀ _ hivi.ne']
      linarith
    have H : B+ε < density c (v i) := hbad (φ i)
    linarith
  have hlim := ge_of_tendsto hcount hlow
  linarith

/-- Combining the profile upper bound with the global lower constructions
gives the exact limit on every deeply-divisible sequence for this cap. -/
theorem density_tendsto_of_profile_upper_and_lower {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hupper : ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F c ≤ B)
    (hlower : ∀ ε > 0, ∀ᶠ n in atTop, B-ε ≤ density c n)
    (u : ℕ → ℕ) (hu : DeeplyDivisible u) :
    Tendsto (fun k => density c (u k)) atTop (𝓝 B) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have he : 0 < (B-b)/2 := by linarith
    exact (hu.1.eventually (hlower _ he)).mono (fun k hk => by linarith)
  · intro b hb
    have he : 0 < (b-B)/2 := by linarith
    exact (eventually_density_le_of_profile_upper hc hc1 hupper u hu _ he).mono
      (fun k hk => by linarith)

/-- A cap-by-cap assembly of the original lower limit. No analytic profile
inequality is assumed beyond the explicit hypothesis for this one cap. -/
theorem liminf_density_eq_of_profile_upper_and_lower {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hupper : ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F c ≤ B)
    (hlower : ∀ ε > 0, ∀ᶠ n in atTop, B-ε ≤ density c n) :
    Filter.liminf (density c) atTop = B := by
  exact liminf_eq_of_eventual_lower_and_subsequence (density c) B c
    (Eventually.of_forall (density_le_cap hc.le)) hlower Nat.factorial factorial_deeplyDivisible.1
    (density_tendsto_of_profile_upper_and_lower hc hc1 hupper hlower Nat.factorial factorial_deeplyDivisible)

/-- Final assembly: only upper bounds for genuine profiles and matching
global lower bounds in the irregular range remain. The regular range is
discharged by the verified upstream finite formula and its ordinary limit. -/
theorem exactLiminf_of_profile_upper_and_global_lower
    (hUpper : ∀ (c : ℝ) (F : ℝ → ℝ), 0 < c → c < 1 →
      DeepSemigroupProfile F → F c ≤ benchmark c)
    (hLower : ∀ c : ℝ, 0 < c → c < 1 → ∀ ε > 0,
      ∀ᶠ n in atTop, benchmark c-ε ≤ density c n) :
    ExactLiminf := by
  intro c hc
  by_cases h1 : 1 ≤ c
  · exact liminf_density_eq_benchmark_cge_one c h1
  · have hc1 := lt_of_not_ge h1
    exact liminf_density_eq_of_profile_upper_and_lower hc hc1.le
      (fun F => hUpper c F hc hc1) (hLower c hc hc1)

/-- The corresponding conditional ordinary limit on every deeply-divisible
sequence. These two analytic obligations are identical to the ones above. -/
theorem deepExact_of_profile_upper_and_global_lower
    (hUpper : ∀ (c : ℝ) (F : ℝ → ℝ), 0 < c → c < 1 →
      DeepSemigroupProfile F → F c ≤ benchmark c)
    (hLower : ∀ c : ℝ, 0 < c → c < 1 → ∀ ε > 0,
      ∀ᶠ n in atTop, benchmark c-ε ≤ density c n) :
    DeepExact := by
  intro c u hc hu
  by_cases h1 : 1 ≤ c
  · exact (density_tendsto_benchmark_cge_one c h1).comp hu.1
  · have hc1 := lt_of_not_ge h1
    exact density_tendsto_of_profile_upper_and_lower hc hc1.le
      (fun F => hUpper c F hc hc1) (hLower c hc hc1) u hu

end JSP000299
