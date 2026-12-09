import JSP000299.ExactOriginal
import JSP000299.SmallCapQuarter

open Filter Topology

namespace JSP000299
open Certificates

/-- The first real-profile bridge is independent of the choice of cap
within the interval; in particular it applies at reciprocal endpoints. -/
private theorem smallCross_profile (m : ℕ) (hm : 5 ≤ m) :
    ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (smallCrossCap m) ≤ smallCrossValue m := by
  apply smallCrossing_profile_upper_from_realized m (by omega)
  intro S scale F p n a A hn hd ha hN hA
  by_cases h6 : 6 ≤ m
  · exact smallCrossing_realized_upper_m6 p n a m h6 hn hd ha hN hA
  have he : m=5 := by omega
  subst m
  norm_num at hN ⊢
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  exact smallCrossing_realized_upper_five_from_physical p n a hn hd ha hN hA
    (smallCrossing5_threeLayers_physical p n a A hn hd hA (ha.mono (fun _ H => H.2.1)) hN hz)
    (smallCrossing5_twoLayers_physical p n a A hn hd hA ha hN hz)

private theorem capProfile_lipschitz {F : ℝ→ℝ} (h : DeepSemigroupProfile F) :
    Monotone F ∧ ∀ s t, s ≤ t → F t-F s ≤ t-s := by
  obtain ⟨_,_,_,_,p⟩ := h
  have H := realized_standard_prefix_bounds p
  exact ⟨H.1,H.2.2⟩

private theorem small_profile_interpolate {F : ℝ→ℝ}
    (hF : DeepSemigroupProfile F) (m : ℕ) (hm : 5 ≤ m) (c : ℝ) :
    F c ≤ max (smallCrossValue m) (c-1/(m:ℝ)) := by
  have hcross := smallCross_profile m hm F hF
  obtain ⟨hM,hL⟩ := capProfile_lipschitz hF
  by_cases h : c ≤ smallCrossCap m
  · exact ((hM h).trans hcross).trans (le_max_left _ _)
  · have hE : smallCrossCap m-1/(m:ℝ)=smallCrossValue m := by
      have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      unfold smallCrossCap smallCrossValue
      field_simp
      <;> ring
    apply le_trans _ (le_max_right _ _)
    linarith only [hcross,hE,hL (smallCrossCap m) c (le_of_not_ge h)]

private theorem small_profile_envelope {F : ℝ→ℝ} (hF : DeepSemigroupProfile F)
    {c : ℝ} (hc : 0 < c) (hq : c ≤ 1/4) :
    F c ≤ (let M : ℝ := (⌈(1:ℝ)/c⌉₊ : ℕ); max (1/(M*(M+1))) (c-1/M)) := by
  by_cases he : c=1/4
  · subst c
    have H := small_profile_interpolate hF 5 (by decide) (1/4)
    norm_num [smallCrossValue] at H ⊢
    exact H
  let m : ℕ := ⌈(1:ℝ)/c⌉₊
  have h₁ : 4 < (1:ℝ)/c := (lt_div_iff₀ hc).2 (by linarith only [lt_of_le_of_ne hq he])
  have h₂ : 4 < (m:ℝ) := h₁.trans_le (Nat.le_ceil _)
  have hm : 5 ≤ m := by
    have h₃ : 4 < m := by exact_mod_cast h₂
    omega
  exact small_profile_interpolate hF m hm c

/-- The profile upper envelope for the whole lower half, reconstructed
from the actual crossing theorems and a single common Lipschitz bound. -/
theorem profile_upper_benchmark_lower_half {F : ℝ→ℝ} (hF : DeepSemigroupProfile F)
    {c : ℝ} (hc : 0 < c) (hhalf : c ≤ 1/2) : F c ≤ benchmark c := by
  obtain ⟨hm,hlip⟩ := capProfile_lipschitz hF
  have right {x b s : ℝ} (hx : x ≤ c) (hb : F x ≤ b) (he : x-s=b) : F c ≤ c-s := by
    linarith only [hb,he,hlip x c hx]
  rw [benchmark,if_neg (show ¬1 ≤ c by linarith only [hhalf]),if_pos hhalf,lowerHalf]
  by_cases hq : c ≤ 1/4
  · rw [if_pos hq]
    exact small_profile_envelope hF hc hq
  rw [if_neg hq]
  by_cases h₁ : c ≤ 79/280
  · rw [if_pos h₁]
    exact (hm h₁).trans (firstCrossing_profileUpper F hF)
  rw [if_neg h₁]
  by_cases h₂ : c ≤ 2/7
  · rw [if_pos h₂]
    exact right (le_of_not_ge h₁) (firstCrossing_profileUpper F hF) (by norm_num)
  rw [if_neg h₂]
  by_cases h₃ : c ≤ 921/3080
  · rw [if_pos h₃]
    exact (hm h₃).trans (secondCrossing_profileUpper F hF)
  rw [if_neg h₃]
  by_cases h₄ : c ≤ 3/10
  · rw [if_pos h₄]
    exact right (le_of_not_ge h₃) (secondCrossing_profileUpper F hF) (by norm_num)
  rw [if_neg h₄]
  by_cases h₅ : c ≤ 67/220
  · rw [if_pos h₅]
    exact (hm h₅).trans (thirdCrossing_profileUpper F hF)
  rw [if_neg h₅]
  by_cases h₆ : c ≤ 1/3
  · rw [if_pos h₆]
    exact right (le_of_not_ge h₅) (thirdCrossing_profileUpper F hF) (by norm_num)
  rw [if_neg h₆]
  by_cases h₇ : c ≤ 23/60
  · rw [if_pos h₇]
    exact (hm h₇).trans (fourthCrossing_profileUpper F hF)
  rw [if_neg h₇]
  by_cases h₈ : c ≤ 2/5
  · rw [if_pos h₈]
    exact right (le_of_not_ge h₇) (fourthCrossing_profileUpper F hF) (by norm_num)
  rw [if_neg h₈]
  by_cases h₉ : c ≤ 59/140
  · rw [if_pos h₉]
    exact (hm h₉).trans (fifthCrossing_profileUpper F hF)
  rw [if_neg h₉]
  by_cases h₁₀ : c ≤ 3/7
  · rw [if_pos h₁₀]
    exact right (le_of_not_ge h₉) (fifthCrossing_profileUpper F hF) (by norm_num)
  rw [if_neg h₁₀]
  by_cases h₁₁ : c ≤ 37/84
  · rw [if_pos h₁₁]
    exact (hm h₁₁).trans (Certificates.lastCrossingUpper F hF)
  · rw [if_neg h₁₁]
    exact right (le_of_not_ge h₁₁) (Certificates.lastCrossingUpper F hF) (by norm_num)

/-- Any strictly smaller real value is uniformly an eventual lower
bound for the normalized original maximum. -/
theorem eventually_density_ge_benchmark_sub {c : ℝ} (hc : 0 < c)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, benchmark c-ε ≤ density c n := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ density c n :=
    Eventually.of_forall (fun _ => by unfold density; positivity)
  have hlt : benchmark c-ε < Filter.liminf (density c) atTop := by
    rw [liminf_density_eq_benchmark c hc]
    linarith only [hε]
  exact (eventually_lt_of_lt_liminf hlt (isBoundedUnder_of_eventually_ge hpos)).mono (fun _ H => H.le)

/-- Every deeply divisible sequence, not just the factorial witness for the
lower limit, attains the full envelope on the lower range. -/
theorem density_tendsto_on_deeply_divisible_lower_half {c : ℝ} (hc : 0 < c) (hhalf : c ≤ 1/2)
    (u : ℕ→ℕ) (hu : DeeplyDivisible u) :
    Tendsto (fun j => density c (u j)) atTop (𝓝 (benchmark c)) :=
  density_tendsto_of_profile_upper_and_lower hc (by linarith only [hhalf])
    (fun _ hF => profile_upper_benchmark_lower_half hF hc hhalf)
    (eventually_density_ge_benchmark_sub hc) u hu

/-- The exact limit on any deeply divisible sequence for every positive
real cap. The reflected range uses the original distinct-subset
complement estimate, whose error tends to zero on the same sequence. -/
theorem deep_exact : DeepExact := by
  intro c u hc hu
  by_cases hlarge : 1 ≤ c
  · exact (density_tendsto_benchmark_cge_one c hlarge).comp hu.1
  · by_cases hhalf : c ≤ 1/2
    · exact density_tendsto_on_deeply_divisible_lower_half hc hhalf u hu
    · have hc₁ : c < 1 := lt_of_not_ge hlarge
      have hc₂ : 1/2 < c := lt_of_not_ge hhalf
      have hlow := density_tendsto_on_deeply_divisible_lower_half
        (show 0 < 1-c by linarith only [hc₁]) (show 1-c ≤ 1/2 by linarith only [hc₂]) u hu
      let e (j : ℕ) := density c (u j) - (density (1-c) (u j)+(c-1/2))
      have he : Tendsto e atTop (𝓝 (0:ℝ)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hu.1.eventually
          (eventually_original_cap_reflection hc₂.le hc₁ (ε/2) (by positivity))] with j hj
        rw [Real.dist_eq,sub_zero]
        exact hj.trans_lt (by linarith only [hε])
      have H := (hlow.add_const (c-1/2)).add he
      rw [add_zero] at H
      have hB : benchmark (1-c)+(c-1/2)=benchmark c := by
        unfold benchmark
        rw [if_neg (show ¬1 ≤ 1-c by linarith only [hc]),
          if_pos (show 1-c ≤ 1/2 by linarith only [hc₂]),if_neg hlarge,if_neg hhalf]
        ring
      rw [hB] at H
      apply H.congr'
      exact Eventually.of_forall (by intro j; dsimp only [e]; ring)

/-- Unpacked original extremum: for every fixed positive real cap and
every deeply divisible sequence of targets, the normalized maxima converge. -/
theorem original_extremum_tendsto_on_deeply_divisible
    (c : ℝ) (u : ℕ→ℕ) (hc : 0 < c) (hu : DeeplyDivisible u) :
    Tendsto
      (fun j => (Erdos361.Statement.F ⌊c*(u j:ℝ)⌋₊ (u j):ℝ)/(u j:ℝ))
      atTop (𝓝 (benchmark c)) :=
  deep_exact c u hc hu

end JSP000299
