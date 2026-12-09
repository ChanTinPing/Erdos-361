import JSP000299.CrossingProfileScale
import JSP000299.Certificates.QuarterSmallMultiplicity
import JSP000299.Certificates.QuarterActualCaps
import JSP000299.Certificates.FiveSevenPhaseProfiles
import JSP000299.Certificates.LastCrossingThreeMiddle

open Filter Topology
namespace JSP000299.Certificates

local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

/-- Actual normalized upper-bound endpoint on a specific multiplicity
region. The premisses are original integer semigroup data, not LP rows. -/
def LastCrossingBranch (region : ℝ→Prop) : Prop :=
  ∀ {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ},
    JSP000299.RealizedPrefixLimit S r F → ∀ (n a : ℕ→ℕ) {A : ℝ},
    region A →
    (∀ᶠ i in atTop,n i∉S i) →
    (∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i) →
    (∀ᶠ i in atTop,0<a i ∧ a i∈S i ∧ ∀ x∈S i,0<x→a i≤x) →
    Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀) →
    Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A) →
    F C₀≤1

/-- Exact coverage assembly of all multiplicity regimes at the last cap.
Only the named four-layer real box cover and narrow six-layer real branch
are parameters to this assembly theorem. -/
theorem lastCrossing_of_remaining
    (central : LastCrossingBranch (fun A=>101/117≤A ∧ A<1))
    (six : LastCrossingBranch (fun A=>2/3≤A ∧ A≤37/54)) :
    ∀ F : ℝ→ℝ, JSP000299.DeepSemigroupProfile F → F (37/84)≤3/28 := by
  have H := JSP000299.deep_profile_upper_at_unitCrossCutoff (3/28:ℝ) C₀ (by norm_num) ?_
  · intro F hF
    norm_num at H
    exact H F hF
  intro S r F p n a A hn hd ha hN hA
  have hN' : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀) := by norm_num at hN ⊢ <;> exact hN
  have hA0 : 0≤A := by
    apply ge_of_tendsto hA
    filter_upwards [p.scaleTop.eventually (eventually_ge_atTop (0:ℝ))] with i hi
    exact div_nonneg (Nat.cast_nonneg _) hi
  rcases hA0.eq_or_lt with h|hPos
  · exact quarter_small_zero p n a hn hd ha hN' (by simpa [←h] using hA)
  have ham := ha.mono (fun _ H=>H.2.1)
  have hap := ha.mono (fun _ H=>H.1)
  have hmin := ha.mono (fun _ H=>H.2.2)
  have hz := realized_prefix_vanish_to_least p a hmin hA
  by_cases hSmall : A≤C₀/17
  · exact quarter_small_positive F (by linarith only [hSmall])
      (JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hPos hn hd ham hN' hA) hz
  by_cases hOrd : A≤C₀/8
  · exact actualQuarter_cap_bound p n a hPos hn hd hap ham hmin hN' hA
      (Or.inr (Or.inr ⟨(lt_of_not_ge hSmall).le,hOrd⟩))
  by_cases hMiddle : A≤C₀/5
  · rcases FiveSeven.five_seven_of_actual p n a (lt_of_not_ge hOrd).le hMiddle
      hn hd hap ham hmin hN' hA with hh|hh
    · exact hh
    · exact six p n a (by simpa [FiveSeven.exceptional6] using hh) hn hd ha hN' hA
  by_cases h4a : A≤101/117
  · exact actualQuarter_cap_bound p n a hPos hn hd hap ham hmin hN' hA
      (Or.inl ⟨(lt_of_not_ge hMiddle).le,h4a⟩)
  by_cases h4b : A<1
  · exact central p n a ⟨(lt_of_not_ge h4a).le,h4b⟩ hn hd ha hN' hA
  by_cases h4c : A≤C₀/4
  · exact actualQuarter_cap_bound p n a hPos hn hd hap ham hmin hN' hA
      (Or.inr (Or.inl ⟨le_of_not_gt h4b,h4c⟩))
  by_cases h3a : A≤10/9
  · exact lastCrossing_three_low p n a A hn hd ham hN' hA hz (lt_of_not_ge h4c).le h3a
  by_cases h3b : A≤4/3
  · exact lastCrossing_three_middle p n a A hn hd ha hN' hA hz (lt_of_not_ge h3a).le h3b
  exact lastCrossing_large_generator p n a A hn hd ham hN' hA hz (lt_of_not_ge h3b).le

#print axioms lastCrossing_of_remaining

end JSP000299.Certificates
