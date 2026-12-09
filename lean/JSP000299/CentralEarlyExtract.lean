import JSP000299.Certificates.CentralBase0Closure

open Filter Topology
open scoped Classical

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- With positive excess in the central four-layer range, take the actual
largest selected integer not exceeding the moving earliest cap. The same
subsequence realizes its limit, its maximum property, and the selected
modulus that excludes the middle gap. No density of the early set is
assumed. -/
theorem exists_centralEarlyMax_of_excess
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hAlo : 101/117≤A) (hAhi : A≤1) (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hamem : ∀ᶠ k in atTop, a k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A)) :
    ∃ (φ m : ℕ→ℕ) (M : ℝ), StrictMono φ ∧ 1≤M ∧ M≤C₀-3*A ∧
      (M≤(C₀-A)/3 ∨ 10/9≤M) ∧ (∀ᶠ k in atTop, m k∈S (φ k)) ∧
      (∀ᶠ k in atTop, m k≤centralEarlyCap (scale∘φ) (a∘φ) k ∧
        ∀ x : ℕ, x∈S (φ k) → x≤centralEarlyCap (scale∘φ) (a∘φ) k → x≤m k) ∧
      Tendsto (fun k => (m k:ℝ)/scale (φ k)) atTop (𝓝 M) := by
  classical
  have hAp : 0<A := by linarith only [hAlo]
  have hAmin : C₀/5≤A := by linarith only [hAlo]
  have hz := realized_prefix_vanish_to_least p a hmin ha
  have hAM := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hAp hn hdeep hamem hN ha
  have hw := centralEarlyMass hAmin hAhi hAM hex
  let E := centralEarlyCap scale a
  have hE : Tendsto (fun i => (E i:ℝ)/scale i) atTop (𝓝 (C₀-3*A)) :=
    tendsto_integer_earlyCap a p.scaleTop (by norm_num) (by linarith only [hAhi]) ha
  let P (i : ℕ) := JSP000299.closedPrefix (S i) (E i)
  have hP (i : ℕ) : (P i).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,(S i).zero_mem⟩⟩
  let m₀ (i : ℕ) := (P i).max' (hP i)
  have hm (i : ℕ) : m₀ i∈P i := Finset.max'_mem _ _
  have hmCap (i : ℕ) : m₀ i≤E i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm i)).1).2
  have hmS (i : ℕ) : m₀ i∈S i := (Finset.mem_filter.mp (hm i)).2
  have hmMax (i x : ℕ) (hx : x∈S i) (hX : x≤E i) : x≤m₀ i :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,hX⟩,hx⟩)
  have hp := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hb : ∀ᶠ i in atTop, (m₀ i:ℝ)/scale i ∈ Set.Icc (0:ℝ) C₀ := by
    filter_upwards [hp] with i hs
    have hc : m₀ i ≤ ⌊C₀*scale i⌋₊ := (hmCap i).trans (Nat.sub_le _ _)
    have hw : (m₀ i:ℝ) ≤ C₀*scale i :=
      (show (m₀ i:ℝ)≤(⌊C₀*scale i⌋₊:ℕ) by exact_mod_cast hc).trans
        (Nat.floor_le (mul_nonneg (by norm_num) hs.le))
    exact ⟨by positivity,(div_le_iff₀ hs).2 hw⟩
  obtain ⟨M,hM,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  let m := m₀∘φ
  have ht := hφ.tendsto_atTop
  have p' := RealizedPrefixLimit_on_subsequence p hφ
  have hm' : Tendsto (fun i => (m i:ℝ)/scale (φ i)) atTop (𝓝 M) := hlim
  have Hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap (scale∘φ) (a∘φ) k ∧
        ∀ x : ℕ, x∈S (φ k) → x≤centralEarlyCap (scale∘φ) (a∘φ) k → x≤m k :=
    Eventually.of_forall (fun k => ⟨hmCap (φ k),hmMax (φ k)⟩)
  have Hmem : ∀ᶠ k in atTop, m k∈S (φ k) := Eventually.of_forall (fun k => hmS (φ k))
  have hMcap : M≤C₀-3*A := by
    apply le_of_tendsto_of_tendsto hm' (hE.comp ht)
    filter_upwards [ht.eventually hp] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmCap (φ i)) hi.le
  have hplateau : F (C₀-3*A)=F M :=
    realized_prefix_plateau_of_earlyMax p' m (E∘φ) hm' (hE.comp ht) Hmax
      hM.1 le_rfl hMcap le_rfl
  have hMA : A<M := by
    by_contra! h
    have h := hz M h
    linarith only [hw,hAhi,hplateau,h]
  have hunit := (realized_standard_prefix_bounds p).2.2 A M hMA.le
  have hMone : 1<M := by
    have h := hz A le_rfl
    linarith only [hw,hplateau,hunit,h]
  have hmodM := JSP000299.certificate_trueAperyModulus_of_prefixLimit p' (n∘φ) m
    (by linarith only [hMone] : 0<M) (ht.eventually hn) (fun d hd => ht.eventually (hdeep d hd))
    Hmem (hN.comp ht) hm'
  have hgap : M≤(C₀-A)/3 ∨ 10/9≤M := by
    by_contra! H
    exact (not_lt_of_ge (centralGapThree_of_modulus hAhi H.1.le H.2.le hz hmodM)) hex
  exact ⟨φ,m,M,hφ,hMone.le,hMcap,hgap,Hmem,Hmax,hm'⟩

end JSP000299.Certificates
