import JSP000299.SmallCapOrdinaryLayers
import JSP000299.SmallMultiplicity
import JSP000299.SmallCapSingleLayer
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299
open Certificates

/-- The exact exceptional layers left by the uniform crossing argument. -/
def OrdinarySmallCrossingLayer (m L : ℕ) : Prop :=
  8 ≤ m ∨ (6 ≤ m ∧ 3 ≤ L) ∨ 5 ≤ L

/-- Genuine small-crossing profile bound, with only the explicitly finite
exceptional layers left to a callback. This includes the shrinking-multiplicity
regime and both one-layer regimes; the usual asymptotic arguments concerning
those regimes are part of the Lean statement, not required as assumptions. -/
theorem smallCrossing_realized_upper_from_exceptional
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) (m : ℕ) (hm : 5≤m) {A : ℝ}
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hactual : ∀ᶠ i in atTop, 0<a i ∧ a i ∈ S i ∧ ∀ x ∈ S i, 0<x → a i≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))))
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hExceptional : ∀ L : ℕ, 2≤L → ¬ OrdinarySmallCrossingLayer m L →
      (L : ℝ)*A≤(m : ℝ)+2 → (m : ℝ)+2≤((L : ℝ)+1)*A → F ((m : ℝ)+2)≤1) :
    F ((m : ℝ)+2) ≤ 1 := by
  let M : ℝ := m
  let C := M+2
  let N := M*(M+1)
  have hM5 : 5≤M := by dsimp only [M]; exact_mod_cast hm
  have hM0 : 0<M := by linarith
  have hC0 : 0≤C := by dsimp only [C]; linarith
  have hA0 : 0≤A := ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop
    (0:ℝ))).mono (fun i hi => by positivity))
  obtain ⟨_,_,hunit⟩ := realized_standard_prefix_bounds p
  have hzero := realized_prefix_vanish_to_least p a
    (hactual.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  by_cases hAz : A=0
  · rw [hAz] at hA
    have hCnum : ((m+2 : ℕ) : ℝ)=C := by simp [C,M]
    have hNC : (C*C : ℝ) < 2*N := by
      have hpp := mul_nonneg (show 0≤M-5 by linarith) (show 0≤M+3 by linarith)
      dsimp only [C,N]
      nlinarith only [hpp]
    have h := shrinking_multiplicity_profile_bound p n a (m+2) (by omega) hC0
      (by rw [hCnum]; exact hNC) hA hN hn hdeep hactual
    refine h.trans ?_
    rw [hCnum, div_self (show C≠0 by dsimp only [C]; linarith)]
  have hApos : 0<A := lt_of_le_of_ne hA0 (Ne.symm hAz)
  have htrue := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hdeep
    (hactual.mono (fun _ H => H.2.1)) hN hA
  by_cases hbig : C≤A
  · rw [hzero C hbig]
    norm_num
  by_cases hhalf : C≤2*A
  · by_cases hMd : A≤M
    · exact smallCrossing_adjustableModulus F m A A (by omega) hMd htrue hzero hunit
        (Or.inl (by linarith only [hhalf]))
    · let E (i : ℕ) := ⌊C*scale i⌋₊
      have hE : Tendsto (fun i => (E i : ℝ)/scale i) atTop (𝓝 C) :=
        tendsto_floor_mul_div scale p.scaleTop C hC0
      have hav : ∀ᶠ i in atTop, a i≤E i := by
        filter_upwards [hA.eventually_lt hE (lt_of_not_ge hbig),
          p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hs
        exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi).le
      have h₀ : Tendsto (fun i => ((0 : ℕ) : ℝ)/scale i) atTop (𝓝 (0:ℝ)) := by
        simp only [Nat.cast_zero, zero_div]
        exact tendsto_const_nhds
      have hP := repeated_profile_endpoint_bound p a E n (fun _ => 0) m (by omega)
        (hactual.mono (fun _ H => H.1)) hav hn (Eventually.of_forall (fun i => (S i).zero_mem))
        hA hE hN h₀
      rw [hzero A le_rfl,sub_zero,sub_zero] at hP
      have hleft : N-M*A≤M := by
        have H := mul_le_mul_of_nonneg_left (show M≤A by linarith) hM0.le
        dsimp only [N]
        nlinarith only [H]
      have hright : M*C-N≤M := by dsimp only [C,N]; nlinarith
      have HH : M * F C ≤ M := hP.trans (max_le hleft hright)
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using HH) hM0
  · let L := ⌊C/A⌋₊
    have hL2 : 2≤L := Nat.le_floor ((le_div_iff₀ hApos).mpr (by push_cast; exact le_of_lt (lt_of_not_ge hhalf)))
    have hl : (L : ℝ)*A≤C := (le_div_iff₀ hApos).mp (Nat.floor_le (div_nonneg hC0 hApos.le))
    have hh : C≤((L : ℝ)+1)*A := ((div_lt_iff₀ hApos).mp (Nat.lt_floor_add_one (C/A))).le
    by_cases hOrd : OrdinarySmallCrossingLayer m L
    · exact smallCrossing_ordinary_layers F m L A hm hL2 hOrd htrue hzero hunit hl hh
    · exact hExceptional L hL2 hOrd hl hh

/-- Full small-crossing upper bound for every m≥8 on arbitrary realized
semigroup profiles in crossing units. -/
theorem smallCrossing_realized_upper_m8
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) (m : ℕ) (hm : 8≤m) {A : ℝ}
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hactual : ∀ᶠ i in atTop, 0<a i ∧ a i ∈ S i ∧ ∀ x ∈ S i, 0<x → a i≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))))
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A)) :
    F ((m : ℝ)+2) ≤ 1 :=
  smallCrossing_realized_upper_from_exceptional p n a m (by omega) hn hdeep hactual hN hA
    (fun L _ h => (h (Or.inl hm)).elim)

end JSP000299
