import JSP000299.Certificates.CentralSelectedLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.List

open Filter Topology
namespace JSP000299
open Certificates

theorem apery_replicate_bound (F : ℝ → ℝ) {N b t : ℝ} (hT : TrueAperyModulus F N b)
    (k : ℕ) (ht : 0≤t) (hs : (k : ℝ)*t ≤ N+b) :
    (k : ℝ)*aperyMass F b t ≤ b := by
  have hnon (u : ℝ) (hu : u ∈ List.replicate k t) : 0≤u := by
    rwa [List.eq_of_mem_replicate hu]
  have h := hT.targetWindow (List.replicate k t) hnon
    (by simpa only [List.sum_replicate, nsmul_eq_mul] using hs)
  simpa only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] using h

/-- Truncated single-layer bound for any actual positive modulus b. The
least selected position a only enters through the vanishing of F below a.
The cap can be truncated first even when it is not below a+b. -/
theorem adjustable_singleLayer_bound
    (F : ℝ → ℝ) (N C a b : ℝ) (k : ℕ) (hk : 0<k) (hN : 0≤N) (hC : 0≤C)
    (hb : TrueAperyModulus F N b) (hzero : ∀ t≤a, F t=0)
    (hunit : ∀ s t : ℝ, s ≤ t → F t-F s ≤ t-s)
    (hfit : C≤a+b ∨ N+b≤(k : ℝ)*(a+b)) :
    F C ≤ max (b/(k : ℝ)) (C-N/(k : ℝ)) := by
  let e := min C ((N+b)/(k : ℝ))
  have hkR : 0<(k : ℝ) := by exact_mod_cast hk
  have hn : 0 ≤ N+b := add_nonneg hN hb.positive.le
  have heC : e≤C := min_le_left _ _
  have he₁ : e≤(N+b)/(k : ℝ) := min_le_right _ _
  have he₀ : 0≤e := le_min hC (div_nonneg hn hkR.le)
  have heb : e≤a+b := by
    rcases hfit with h|h
    · exact heC.trans h
    · exact he₁.trans ((div_le_iff₀ hkR).2 (by simpa only [mul_comm (a+b) _] using h))
  have hr : (k : ℝ)*e≤N+b := by
    simpa only [mul_comm e _] using (le_div_iff₀ hkR).1 he₁
  have ha := apery_replicate_bound F hb k he₀ hr
  rw [aperyMass,hzero (e-b) (by linarith only [heb]),sub_zero] at ha
  have hb' : F e≤b/(k : ℝ) :=
    (le_div_iff₀ hkR).2 (by simpa only [mul_comm (F e) _] using ha)
  have hdiff := hunit e C heC
  by_cases h : C ≤ (N+b)/(k : ℝ)
  · rw [show e=C from min_eq_left h] at hb'
    exact hb'.trans (le_max_left _ _)
  · have he : e=(N+b)/(k : ℝ) := min_eq_right (le_of_not_ge h)
    rw [he,add_div] at hdiff hb'
    apply le_trans _ (le_max_right _ _)
    linarith only [hdiff,hb']

/-- In the small-cap crossing units, all genuine moduli b≤m that pass the
single-layer truncated cutoff test yield the target upper bound F(C)≤1. -/
theorem smallCrossing_adjustableModulus
    (F : ℝ → ℝ) (m : ℕ) (a b : ℝ) (hm : 1≤m) (hbcap : b ≤ (m : ℝ))
    (hb : TrueAperyModulus F ((m : ℝ)*((m : ℝ)+1)) b)
    (hzero : ∀ t≤a, F t=0)
    (hunit : ∀ s t : ℝ, s ≤ t → F t-F s ≤ t-s)
    (hfit : (m : ℝ)+2≤a+b ∨ (m : ℝ)*((m : ℝ)+1)+b≤(m : ℝ)*(a+b)) :
    F ((m : ℝ)+2) ≤ 1 := by
  have hm' : 0<(m : ℝ) := by exact_mod_cast (show 0<m by omega)
  have h := adjustable_singleLayer_bound F ((m : ℝ)*((m : ℝ)+1)) ((m : ℝ)+2) a b m
    (by omega) (by positivity) (by positivity) hb hzero hunit hfit
  apply h.trans
  apply max_le
  · exact (div_le_iff₀ hm').2 (by simpa only [one_mul] using hbcap)
  · have he : (m : ℝ)*((m : ℝ)+1)/(m : ℝ) = (m : ℝ)+1 := by
      rw [mul_comm (m : ℝ) _, mul_div_cancel_right₀ _ hm'.ne']
    rw [he]
    linarith

/-- If a true profile exceeds the crossing benchmark then the window of
usable positive true moduli is a plateau. This is the common forced-gap
input for exceptional small caps. -/
theorem smallCrossing_adjustableGap
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ → ℕ) (m : ℕ) (a : ℝ) (hm : 2≤m)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hN : Tendsto (fun k => (n k : ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))))
    (hzero : ∀ t≤a, F t=0) (hmono : Monotone F)
    (hunit : ∀ s t : ℝ, s ≤ t → F t-F s ≤ t-s)
    (hbad : 1 < F ((m : ℝ)+2))
    {s t : ℝ} (hs0 : 0<s)
    (hs : (m : ℝ)*((m : ℝ)+1-a) ≤ ((m : ℝ)-1)*s) (hst : s≤t) (ht : t≤(m : ℝ)) :
    F t=F s := by
  apply le_antisymm _ (hmono hst)
  by_contra! hg
  obtain ⟨b,hb,htrue⟩ := exists_trueAperyModulus_of_prefix_growth p n hs0 hst hg hn hdeep hN
  have hm' : 2≤(m : ℝ) := by exact_mod_cast hm
  have hbb := mul_le_mul_of_nonneg_left hb.1 (show 0≤(m : ℝ)-1 by linarith)
  have hfit : (m : ℝ)*((m : ℝ)+1)+b≤(m : ℝ)*(a+b) := by nlinarith only [hs,hbb]
  exact not_lt_of_ge (smallCrossing_adjustableModulus F m a b (by omega) (hb.2.trans ht)
    htrue hzero hunit (Or.inr hfit)) hbad

end JSP000299
