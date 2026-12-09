import JSP000299.Certificates.QuarterActualGeometry
import JSP000299.Certificates.OrdinaryBridge

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def actualQuarter (F : ℝ→ℝ) (A : ℝ) (i : ℕ) : ℝ :=
  aperyMass F A (C₀-(i:ℝ)*A/4)

/-- All seven premises used by the quarter-window certificates hold
simultaneously for every real profile of genuine semigroups, for any
number of nonempty thresholds. -/
theorem actualQuarter_family
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ} (hA0 : 0<A)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hmin : ∀ᶠ i in atTop,∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    QuarterWindowFamily A (actualQuarter F A) := by
  obtain ⟨hm,hNonneg,hLip⟩ := realized_standard_prefix_bounds p
  have hZ := realized_prefix_vanish_to_least p a hmin hA
  have hZA := hZ A le_rfl
  have hRules := JSP000299.realized_apery_rules_of_prefixLimit p n a hA0 hn hd ha0 ha hN hA
  have hMon : Monotone (aperyMass F A) := hRules.monotone
  have hTMono : ∀ {d : ℕ}, Antitone (threshold A : Fin d→ℝ) := by
    intro d i j hij
    have h : (i.val:ℝ)≤(j.val:ℝ) := by exact_mod_cast (show i.val≤j.val from hij)
    have hh := mul_le_mul_of_nonneg_right h hA0.le
    dsimp only [threshold]
    linarith only [hh]
  intro d hT
  have hThresholdNonneg (I : List (Fin d)) :
      ∀ t∈I.map (threshold A), 0≤t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact hA0.le.trans (hT i)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact sub_nonneg.mpr (hm (sub_le_self _ hA0.le))
  · intro i
    exact hRules.capacity (threshold A i)
  · intro i j hij
    exact hMon (hTMono hij)
  · intro i
    have h := hLip A (threshold A i) (hT i)
    rw [hZA,sub_zero] at h
    have h' : aperyMass F A (threshold A i)≤F (threshold A i) := by
      unfold aperyMass
      linarith only [hNonneg (threshold A i-A)]
    change aperyMass F A (threshold A i)+((i.val:ℝ)/4+1)*A≤C₀
    have ht : threshold A i=C₀-(i.val:ℝ)*A/4 := rfl
    nlinarith only [h,h',ht]
  · intro I hI hB
    have H := hRules.targetWindow (I.map (threshold A)) (hThresholdNonneg I) hB
    simpa only [List.map_map,Function.comp_def,aperyMass,threshold,actualQuarter] using H
  · intro I j hI hB
    have ht : threshold A j<N₀ := by
      have hh : 0≤(j.val:ℝ)*A/4 := by positivity
      unfold threshold
      linarith only [hh]
    have H := realized_apery_list_growth p n a hA0.le hn hd ha0 ha hN hA hMon
      (I.map (threshold A)) (hThresholdNonneg I) (hA0.le.trans (hT j)) hB ht
    simpa only [List.map_map,Function.comp_def,threshold,actualQuarter] using H
  · intro i j k hk
    exact realized_shifted_apery_endpoint p n a hA0 (hT i) hn ha0 ha hN hA hZA hNonneg j k (by omega)

/-- Discrete quarter samples at every fourth index telescope through the
entire selected prefix. The terminal threshold at the least generator may
equal that generator, since its single atom disappears. -/
theorem sum_actualQuarter (F : ℝ→ℝ) (A : ℝ) (L : ℕ) :
    (∑ i : Fin L, actualQuarter F A (4*i.val)) =
      F C₀-F (C₀-(L:ℝ)*A) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => actualQuarter F A (4*i))]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,ih]
    have hT : C₀-(((4*L:ℕ):ℝ)*A/4)=C₀-(L:ℝ)*A := by push_cast; ring
    have hT' : (C₀-(L:ℝ)*A)-A=C₀-((L+1:ℕ):ℝ)*A := by push_cast; ring
    simp only [actualQuarter,aperyMass,hT,hT']
    ring

end JSP000299.Certificates
