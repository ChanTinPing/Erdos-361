import JSP000299.SmallCrossingProfile
import JSP000299.SmallCrossingLower
import JSP000299.ProfileToOriginal
import JSP000299.ProfileScale
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace JSP000299
open Certificates

private noncomputable def leastPositive (S : AddSubmonoid ℕ) : ℕ := by
  classical
  exact if h : ∃ x : ℕ, 0 < x ∧ x ∈ S then Nat.find h else 1

private theorem leastPositive_spec (S : AddSubmonoid ℕ) (h : ∃ x : ℕ,0 < x∧x∈S) :
    0 < leastPositive S ∧ leastPositive S∈S ∧ ∀ x ∈ S,0 < x→leastPositive S ≤ x := by
  classical
  unfold leastPositive
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun x hx hxp => Nat.find_min' h ⟨hxp,hx⟩⟩

/-- Turn an upper theorem stated for true least-positive-element limits in
crossing units into an upper theorem on every actual normalized original
profile. The least positive ratio is extracted from compactness. -/
theorem smallCrossing_profile_upper_from_realized (m : ℕ) (hm : 0 < m)
    (hreal : ∀ {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ},
      RealizedPrefixLimit S scale F → ∀ (n a : ℕ → ℕ) {A : ℝ},
      (∀ᶠ k in atTop, n k ∉ S k) →
      (∀ d : ℕ, 0 < d → ∀ᶠ k in atTop, d ∣ n k) →
      (∀ᶠ i in atTop, 0 < a i ∧ a i∈S i ∧ ∀ x∈S i, 0 < x→a i ≤ x) →
      Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))) →
      Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A) → F ((m : ℝ)+2) ≤ 1) :
    ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F (smallCrossCap m) ≤ smallCrossValue m := by
  intro F hprofile
  obtain ⟨n,S,hdeep,hFrob,p⟩ := hprofile
  let ρ := smallCrossValue m
  let N : ℝ := (m : ℝ)*((m : ℝ)+1)
  let scale (i : ℕ) : ℝ := ρ*(n i : ℝ)
  let G (t : ℝ) : ℝ := F (ρ*t)/ρ
  let a (i : ℕ) : ℕ := leastPositive (S i)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hρ : 0 < ρ := by dsimp only [ρ,smallCrossValue]; positivity
  have p' : RealizedPrefixLimit S scale G := p.rescale ρ hρ
  have hpos := p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hnatpos := hdeep.1.eventually (eventually_gt_atTop (0:ℕ))
  have hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N) := by
    have H : Tendsto (fun i => (n i : ℝ)/(n i : ℝ)) atTop (𝓝 (1:ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hnatpos] with i hi
      symm
      exact div_self (by exact_mod_cast hi.ne')
    have hn' := tendsto_div_rescaled_denominator H ρ
    have he : 1/ρ=N := by
      dsimp only [ρ,smallCrossValue,N]
      simp only [one_div, inv_inv]
    rwa [he] at hn'
  have hactual : ∀ᶠ i in atTop,(0 < a i ∧ a i∈S i ∧ ∀ x∈S i,0 < x→a i ≤ x) ∧ a i ≤ n i+1 := by
    filter_upwards [hFrob] with i hi
    have hn1 := hi.2 (n i+1) (by omega)
    have ha : ∃ x : ℕ,0 < x∧x∈S i := ⟨n i+1,by omega,hn1⟩
    have H := leastPositive_spec (S i) ha
    exact ⟨H,H.2.2 _ hn1 (by omega)⟩
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp p'.scaleTop
  have HH := hN.add hinv
  rw [add_zero] at HH
  have hclose := HH.eventually (gt_mem_nhds (show N < N+1 by linarith))
  have hcompact : ∀ᶠ i in atTop, (a i : ℝ)/scale i ∈ Set.Icc 0 (N+1) := by
    filter_upwards [hactual,hclose,hpos] with i ha hi his
    have hc : (a i : ℝ) ≤ (n i : ℝ)+1 := by exact_mod_cast ha.2
    have hh := div_le_div_of_nonneg_right hc his.le
    rw [add_div] at hh
    exact ⟨by positivity,hh.trans hi.le⟩
  obtain ⟨A,_,φ,hφ,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := N+1)).tendsto_subseq' hcompact.frequently
  have hΦ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have H := hreal (RealizedPrefixLimit_on_subsequence p' hφ) (n ∘ φ) (a ∘ φ)
    (hΦ.eventually (hFrob.mono (fun _ hi => hi.1))) (fun d hd => hΦ.eventually (hdeep.2 d hd))
    (hΦ.eventually (hactual.mono (fun _ hi => hi.1))) (hN.comp hΦ) hA
  have he : ρ*((m : ℝ)+2)=smallCrossCap m := by
    dsimp only [ρ,smallCrossValue,smallCrossCap]
    ring
  change F (ρ*((m : ℝ)+2))/ρ ≤ 1 at H
  rw [he] at H
  simpa only [one_mul,ρ] using (div_le_iff₀ hρ).mp H

/-- Exact original liminf at the infinite family of small crossing caps
with m ≥ 8, including all deeply divisible subsequences on the way. -/
theorem liminf_density_smallCrossCap_m8 (m : ℕ) (hm : 8 ≤ m) :
    Filter.liminf (density (smallCrossCap m)) atTop = benchmark (smallCrossCap m) := by
  rw [benchmark_smallCrossCap m (by omega)]
  apply liminf_density_eq_of_profile_upper_and_lower (smallCrossCap_pos m (by omega))
    ((smallCrossCap_le_quarter m (by omega)).trans (by norm_num))
  · apply smallCrossing_profile_upper_from_realized m (by omega)
    intro S scale F p n a A hn hd ha hN hA
    exact smallCrossing_realized_upper_m8 p n a m hm hn hd ha hN hA
  · exact eventually_density_lower_at_smallCrossCap m (by omega)

end JSP000299
