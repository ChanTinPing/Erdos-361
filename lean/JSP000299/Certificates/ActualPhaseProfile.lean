import JSP000299.Certificates.ActualPhaseLadder
import JSP000299.Certificates.QuarterActualGeometry

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

noncomputable def phaseTime (C A : ℝ) (Q i : ℕ) : ℝ := C-(i:ℝ)*A/(Q:ℝ)

theorem phaseTime_add (C A : ℝ) {Q : ℕ} (hQ : 0<Q) (u l : ℕ) :
    phaseTime C A Q (u+Q*l)=phaseTime C A Q u-(l:ℝ)*A := by
  unfold phaseTime
  have hh : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  push_cast
  field_simp [hh]
  <;> ring

structure TruePhaseProfile (N C A : ℝ) (Q : ℕ) (z : ℕ→ℝ) : Prop where
  nonneg : ∀ i, 0≤z i
  period : ∀ i, z i≤A
  anti : Antitone z
  slope : ∀ i j, i≤j → z i-z j≤((j:ℝ)-(i:ℝ))*A/(Q:ℝ)
  span : ∀ i, A≤phaseTime C A Q i → z i≤phaseTime C A Q i-A
  window : ∀ I : List ℕ, (∀ i∈I,0≤phaseTime C A Q i) →
    (I.map (phaseTime C A Q)).sum≤N+A → (I.map z).sum≤A
  sublevel : ∀ (I : List ℕ) (j : ℕ), (∀ i∈I,0≤phaseTime C A Q i) →
    0≤phaseTime C A Q j → (I.map (phaseTime C A Q)).sum≤phaseTime C A Q j →
    (I.map z).sum≤z j
  endpoint : ∀ (i j k : ℕ), A≤phaseTime C A Q i → 2≤k →
    z i≤max ((N-(j:ℝ)*A)/(k:ℝ)-A) (phaseTime C A Q i-(N-(j:ℝ)*A)/(k:ℝ))
  phase : ∀ u d (I : Finset ℕ) L, I⊆Finset.range L →
    (∑ j∈I, (z (u+Q*j)-z ((u+d)+Q*j)))≤(d:ℝ)*A/(Q:ℝ)

/-- Varying the subdivision denominator does not change any physical law.
The phase field is a true common physical interval capacity. -/
theorem truePhaseProfile_of_actual
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {N C A : ℝ}
    (hCN : C<N) (hA0 : 0<A) {Q : ℕ} (hQ : 0<Q)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hmin : ∀ᶠ i in atTop,∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    TruePhaseProfile N C A Q (aperyMass F A ∘ phaseTime C A Q) := by
  obtain ⟨hF,hNonneg,hLip⟩ := realized_standard_prefix_bounds p
  have hZ := realized_prefix_vanish_to_least p a hmin hA
  have hRules := JSP000299.realized_apery_rules_of_prefixLimit p n a hA0 hn hd ha0 ha hN hA
  have hR : Monotone (aperyMass F A) := hRules.monotone
  have hT : Antitone (phaseTime C A Q) := by
    intro i j hij
    have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i:ℝ)≤j) hA0.le
    exact sub_le_sub_left (div_le_div_of_nonneg_right hm (by positivity)) _
  have hAbove (i : ℕ) : phaseTime C A Q i≤C := sub_le_self _ (by positivity)
  have hDiff (i j : ℕ) : phaseTime C A Q i-phaseTime C A Q j=((j:ℝ)-(i:ℝ))*A/(Q:ℝ) := by
    unfold phaseTime
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact sub_nonneg.mpr (hF (sub_le_self _ hA0.le))
  · intro i
    exact hRules.capacity _
  · intro i j hij
    exact hR (hT hij)
  · intro i j hij
    have hTij := hT hij
    have ha := hF (sub_le_sub_right hTij A)
    have hh := hLip _ _ hTij
    change aperyMass F A (phaseTime C A Q i)-aperyMass F A (phaseTime C A Q j)≤_
    unfold aperyMass
    linarith only [hh,ha,hDiff i j]
  · intro i hi
    have h := hLip A (phaseTime C A Q i) hi
    rw [hZ A le_rfl,sub_zero] at h
    change aperyMass F A (phaseTime C A Q i)≤_
    unfold aperyMass
    linarith only [h,hNonneg (phaseTime C A Q i-A)]
  · intro I hI hw
    have H := hRules.targetWindow (I.map (phaseTime C A Q))
      (fun t ht => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht; exact hI _ hi) hw
    simpa only [List.map_map,Function.comp_def,aperyMass] using H
  · intro I j hI hj hsum
    have H := realized_apery_list_growth p n a hA0.le hn hd ha0 ha hN hA hR
      (I.map (phaseTime C A Q))
      (fun t ht => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht; exact hI _ hi)
      hj hsum ((hAbove j).trans_lt hCN)
    simpa only [List.map_map,Function.comp_def] using H
  · intro i j k hi hk
    exact realized_shifted_apery_endpoint p n a hA0 hi hn ha0 ha hN hA (hZ A le_rfl) hNonneg j k hk
  · intro u d I L hI
    have hOr : phaseTime C A Q (u+d)≤phaseTime C A Q u := hT (by omega)
    have H := apery_aligned_difference_le_physical hF hR hOr I L hI
    have H' := hLip _ _ hOr
    change (∑ j∈I, (aperyMass F A (phaseTime C A Q (u+Q*j))-
      aperyMass F A (phaseTime C A Q ((u+d)+Q*j))))≤_
    simp only [phaseTime_add C A hQ]
    refine H.trans (H'.trans ?_)
    rw [hDiff]
    push_cast
    ring_nf <;> exact le_rfl

end JSP000299.Certificates
