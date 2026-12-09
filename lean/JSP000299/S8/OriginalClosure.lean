import JSP000299.S8.Shrinking
import JSP000299.S8.TwoLayer
import JSP000299.S8.FourFiveFinish
import JSP000299.S8.Ordinary4
import JSP000299.S8.Ordinary5
import JSP000299.S8.Ordinary6
import JSP000299.S8.Ordinary7
import JSP000299.S8.Ordinary8
import JSP000299.S8.Ordinary9
import JSP000299.S8.Ordinary10
import JSP000299.S8.Ordinary11
import JSP000299.S8.Ordinary12
import JSP000299.S8.Ordinary13
import JSP000299.S8.Ordinary14
import JSP000299.FourthCrossingOriginal

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- The three-layer input to the complete S8 profile elimination. -/
def ThreeScore : Prop :=
  ∀ {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ},
    RealizedPrefixLimit S scale F →
    ∀ (n a : ℕ→ℕ) (A : ℝ),
    (∀ᶠ i in atTop,n i∉S i) →
    (∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i) →
    (∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x) →
    Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR) →
    Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A) →
    TrueAperyModulus F targetR A → capR≤4*A → 3*A≤capR → F capR≤1

theorem realized_upper_of_three (three : ThreeScore)
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A)) : F capR≤1 := by
  let C := capR
  have hc : C=59/14 := rfl
  have hA0 : 0≤A := ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop
    (0:ℝ))).mono (fun _ H=>by positivity))
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  by_cases hAZ : A=0
  · rw [hAZ] at hA
    exact shrinking_score p n a hn hd ha hN hA
  have hApos := lt_of_le_of_ne hA0 (Ne.symm hAZ)
  have hsel := ha.mono (fun _ H=>H.2.1)
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd hsel hN hA
  by_cases hhalf : C≤2*A
  · exact oneLayer_score p n a A hn hd hsel hN hA hz hhalf
  let L := ⌊C/A⌋₊
  have hL : 2≤L := Nat.le_floor ((le_div_iff₀ hApos).mpr (by push_cast; exact (lt_of_not_ge hhalf).le))
  have hlo : (L:ℝ)*A≤C := (le_div_iff₀ hApos).mp (Nat.floor_le (div_nonneg (by norm_num [hc]) hA0))
  have hhi : C≤((L:ℝ)+1)*A := ((div_lt_iff₀ hApos).mp (Nat.lt_floor_add_one (C/A))).le
  by_cases hL2 : L=2
  · rw [hL2] at hlo hhi; norm_num at hlo hhi
    exact twoLayers_score p n a A hn hd ha hN hA ht hhi hlo
  by_cases hL3 : L=3
  · rw [hL3] at hlo hhi; norm_num at hlo hhi
    exact three p n a A hn hd ha hN hA ht hhi hlo
  by_cases hL4 : L=4
  · rw [hL4] at hlo hhi; norm_num at hlo hhi
    exact ordinary_layers_4 p n A hn hN ht hz
      (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
      (four_low_score p n a A hn hd ha hN hA ht) (four_high_score p n a A hn hd ha hN hA ht)
  by_cases hL5 : L=5
  · rw [hL5] at hlo hhi; norm_num at hlo hhi
    apply ordinary_layers_5 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
    intro h1 h2
    by_cases HH : A≤32/39
    · exact five_low_score p n a A hn hd ha hN hA ht h1 HH
    · exact five_high_score p n a A hn hd ha hN hA ht (lt_of_not_ge HH).le h2
  by_cases hL15 : 15≤L
  · exact ordinary_ge_fifteen F A L hL15 ht hlo hhi hz
  have hL' : 6≤L := by omega
  have hL'' : L≤14 := by omega
  interval_cases L <;> norm_num at hlo hhi
  · exact ordinary_layers_6 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_7 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_8 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_9 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_10 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_11 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_12 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_13 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])
  · exact ordinary_layers_14 p n A hn hN ht hz (by linarith only [hc,hhi]) (by linarith only [hc,hlo])

end JSP000299.S8

namespace JSP000299
open Certificates

theorem fifthCrossing_profileUpper_of_three (three : S8.ThreeScore) :
    ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (59/140)≤1/10 := by
  have H := deep_profile_upper_at_unitCrossCutoff (1/10) S8.capR (by norm_num) (by
    intro S scale F p n a A hn hd ha hN hA
    norm_num [S8.targetR] at hN ⊢
    exact S8.realized_upper_of_three three p n a hn hd ha hN hA)
  norm_num [S8.capR] at H
  exact H

theorem clipped_two_fifth_bands_saturated {c : ℝ} (hc : 2/5≤c) :
    clippedBandEnvelope 5 2 c=1/10 := by
  have hI : Finset.Icc 1 2=({1,2}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/5≤c by linarith only [hc]),min_eq_right hc]
  norm_num

theorem clipped_three_seventh_bands {c : ℝ} (hc : 2/5≤c) (h₁ : c≤3/7) :
    clippedBandEnvelope 7 3 c=c-9/28 := by
  have hI : Finset.Icc 1 3=({1,2,3}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2,3}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/7≤c by linarith only [hc]),
    min_eq_right (show 2/7≤c by linarith only [hc]),min_eq_left h₁]
  rw [max_eq_right (show 0≤c-3/8 by linarith only [hc])]
  norm_num <;> ring

/-- The entire real cap interval between two fifths and three sevenths. -/
theorem liminf_density_two_fifths_to_three_sevenths_of_profile
    (upper : ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (59/140)≤1/10)
    {c : ℝ} (hc : 2/5≤c) (hc' : c≤3/7) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases he : c=2/5
  · subst c; exact liminf_density_to_two_fifths (by norm_num) le_rfl
  have hcL : 2/5<c := lt_of_le_of_ne hc (Ne.symm he)
  have hbench : benchmark c=max (1/10) (c-9/28) := by
    rw [benchmark,if_neg (show ¬1≤c by linarith),if_pos (show c≤1/2 by linarith),
      lowerHalf,if_neg (show ¬c≤1/4 by linarith),if_neg (show ¬c≤79/280 by linarith),
      if_neg (show ¬c≤2/7 by linarith),if_neg (show ¬c≤921/3080 by linarith),
      if_neg (show ¬c≤3/10 by linarith),if_neg (show ¬c≤67/220 by linarith),
      if_neg (show ¬c≤1/3 by linarith),if_neg (show ¬c≤23/60 by linarith),
      if_neg (not_le_of_gt hcL)]
    by_cases h : c≤59/140
    · rw [if_pos h,max_eq_left (by linarith only [h])]
    · rw [if_neg h,if_pos hc',max_eq_right (by linarith only [lt_of_not_ge h])]
  rw [hbench]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := upper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c≤59/140
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (59/140) c (lt_of_not_ge h).le]
  · intro ε hε
    have H1 := eventually_density_lower_by_open_bands 5 2 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_two_fifth_bands_saturated hc] at H1
    have H2 := eventually_density_lower_by_open_bands 7 3 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_three_seventh_bands hc hc'] at H2
    filter_upwards [H1,H2] with n ha hb
    rw [←max_sub_sub_right]
    exact max_le ha hb

end JSP000299
