import JSP000299.FourthCrossingThreeSetup
import JSP000299.RepeatedEndpointLimit

open Filter Topology
open scoped Classical
namespace JSP000299.FourthCrossing
open Certificates

/-- The high early window is attacked with the same actual choice of its
minimum and the low Lev section, on a common subsequence. -/
theorem threeLayers_mixed
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hne : ∀ᶠ i in atTop, 2∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hAlo : 4/3≤A) (hG : F (threeGap A)=F (9/5))
    (hv : F (9/5)<F (capR-2*A)) (hbad : 1-5*A/8<F (capR-2*A)) : False := by
  let V := capR-2*A
  let G := threeGap A
  let u := F G
  let v := F V-F (9/5)
  have hc : capR=23/5 := rfl
  have hNR : targetR=12 := rfl
  have hGr : G=(capR-A)/2 := rfl
  have hVr : V=capR-2*A := rfl
  have hV : 9/5<V := by
    by_contra! h
    exact hv.not_ge ((realized_standard_prefix_bounds p).1 h)
  have hAhi : A<7/5 := by linarith only [hc,hVr,hV]
  have hv0 : 0<v := sub_pos.mpr hv
  have huv : 1-5*A/8<u+v := by
    change 1-5*A/8<F G+(F V-F (9/5))
    rw [hG]
    linarith only [hbad]
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  let l (i : ℕ) := ⌊(9/5:ℝ)*r i⌋₊
  let h (i : ℕ) := ⌊V*r i⌋₊
  let j (i : ℕ) := 2*a i
  have hl := tendsto_floor_mul_div r p.scaleTop (9/5) (by norm_num)
  have hh := tendsto_floor_mul_div r p.scaleTop V (by linarith only [hV])
  have hj : Tendsto (fun i => (j i:ℝ)/r i) atTop (𝓝 (2*A)) := by
    simpa only [j,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hA.const_mul 2
  have hjmem : ∀ᶠ i in atTop, j i∈S i := ha.mono (fun i H => by
    simpa only [j,Nat.nsmul_eq_mul] using (S i).nsmul_mem H.2.1 2)
  have hRpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hlpos : ∀ᶠ i in atTop, 0<l i := by
    filter_upwards [hl.eventually (lt_mem_nhds (show (0:ℝ)<9/5 by norm_num))] with i hi
    by_contra! he
    change 0<(l i:ℝ)/r i at hi
    rw [Nat.eq_zero_of_le_zero he] at hi
    norm_num at hi
  have hle : ∀ᶠ i in atTop, l i≤h i := by
    filter_upwards [hl.eventually_lt hh hV,hRpos] with i H hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp H).le
  have he := repeated_profile_endpoint_bound p l h n j 5 (by decide) hlpos hle hn hjmem hl hh hN hj
  change 5*v≤ max (targetR-2*A-5*(9/5)) (5*V-(targetR-2*A)) at he
  rw [show 5*(9/5:ℝ)=9 by norm_num] at he
  rw [max_eq_left (by linarith only [hNR,hVr,hc,hAlo])] at he
  have hvb : 5*v≤3-2*A := by linarith only [he,hNR]
  have hu : 2/5-9*A/40<u := by linarith only [hvb,huv]
  have hu0 : 0<u := by linarith only [hu,hAhi]
  obtain ⟨φ,b,q,B,Q,g₀,k₀,hφ,hB,hQ,hg₀,hk₀,hVspan,hBlim,_,_,hsrcV⟩ :=
    exists_realized_lev_internal_window p (by norm_num : (0:ℝ)<9/5) hV hv
  change (g₀:ℝ)*(k₀:ℝ)*v≤Q-B at hVspan
  have hBcap : B≤V-v := by
    have H : (1:ℝ)≤(g₀:ℝ)*(k₀:ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hg₀) (Nat.ne_of_gt hk₀))
    have H' := mul_le_mul_of_nonneg_right H hv0.le
    linarith only [H',hVspan,hQ]
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  let a₁ := a ∘ φ
  let n₁ := n ∘ φ
  have hφ' := hφ.tendsto_atTop
  have p₁ := RealizedPrefixLimit_on_subsequence p hφ
  have ha₁ : ∀ᶠ i in atTop, 0<a₁ i ∧ a₁ i∈S₁ i ∧ ∀ x∈S₁ i, 0<x→a₁ i≤x := hφ'.eventually ha
  have hA₁ : Tendsto (fun i => (a₁ i:ℝ)/r₁ i) atTop (𝓝 A) := hA.comp hφ'
  have hn₁ : ∀ᶠ i in atTop, n₁ i∉S₁ i := hφ'.eventually hn
  have hne₁ : ∀ᶠ i in atTop, 2∣n₁ i := hφ'.eventually hne
  have hN₁ : Tendsto (fun i => (n₁ i:ℝ)/r₁ i) atTop (𝓝 targetR) := hN.comp hφ'
  have hb₁ : ∀ᶠ i in atTop, b i∈S₁ i := hsrcV.mono (fun _ H => H.included _ H.min_mem)
  have hAG : A<G := by linarith only [hGr,hc,hAhi]
  have hUF : F A<F G := by rw [hFA]; exact hu0
  obtain ⟨ψ,d,D,g,k,hψ,hDG,hg,hk,hspan,hDlim,hsrc⟩ :=
    exists_realized_lev_profile_section p₁ a₁ ha₁ hA₁ (by linarith only [hAlo]) hAG hUF
  let S₂ := S₁ ∘ ψ
  let r₂ := r₁ ∘ ψ
  let a₂ := a₁ ∘ ψ
  let n₂ := n₁ ∘ ψ
  let b₂ := b ∘ ψ
  let top (i : ℕ) := ⌊G*r₂ i⌋₊
  let P (i : ℕ) := (Finset.Icc (a₂ i) (top i)).filter (·∈S₂ i)
  have hψ' := hψ.tendsto_atTop
  have p₂ := RealizedPrefixLimit_on_subsequence p₁ hψ
  have hA₂ : Tendsto (fun i => (a₂ i:ℝ)/r₂ i) atTop (𝓝 A) := hA₁.comp hψ'
  have hN₂ : Tendsto (fun i => (n₂ i:ℝ)/r₂ i) atTop (𝓝 targetR) := hN₁.comp hψ'
  have hB₂ : Tendsto (fun i => (b₂ i:ℝ)/r₂ i) atTop (𝓝 B) := hBlim.comp hψ'
  have hn₂ : ∀ᶠ i in atTop, n₂ i∉S₂ i := hψ'.eventually hn₁
  have hne₂ : ∀ᶠ i in atTop, 2∣n₂ i := hψ'.eventually hne₁
  have hb₂ : ∀ᶠ i in atTop, b₂ i∈S₂ i := hψ'.eventually hb₁
  have htop : Tendsto (fun i => (top i:ℝ)/r₂ i) atTop (𝓝 G) :=
    tendsto_floor_mul_div r₂ p₂.scaleTop G (by linarith only [hAlo,hAG])
  have hapos : ∀ᶠ i in atTop, 0<a₂ i := hψ'.eventually (ha₁.mono (fun _ H => H.1))
  have htop' : ∀ᶠ i in atTop, a₂ i≤top i := by
    filter_upwards [hA₂.eventually_lt htop hAG,
      p₂.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r₂ i) atTop (𝓝 u) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₂ a₂ top hapos htop' hA₂ htop
    rw [hFA,sub_zero] at H
    exact H
  change (g:ℝ)*(k:ℝ)*(F G-F A)≤D-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(k:ℝ)*u≤D-A at hspan
  have hType : (g=1 ∧ k=1) ∨ (g=1 ∧ k=2) ∨ (g=2 ∧ k=1) := by
    have hprod : g*k<3 := by
      by_contra! H
      have HR : (3:ℝ)≤(g:ℝ)*(k:ℝ) := by exact_mod_cast H
      have H' := mul_le_mul_of_nonneg_right HR hu0.le
      linarith only [H',hDG,hspan,hGr,hc,hu,hAlo]
    have h1 := Nat.le_mul_of_pos_right g hk
    have h2 := Nat.le_mul_of_pos_left k hg
    have h3 : g≤2 := by omega
    have h4 : k≤2 := by omega
    interval_cases g <;> interval_cases k <;> norm_num at *
  have H (s t : ℕ) (hst : 2*k≤s)
      (hcng : ∀ᶠ i in atTop, (g:ℤ)∣(n₂ i:ℤ)-(t:ℤ)*b₂ i-(s:ℤ)*a₂ i)
      (hl : (t:ℝ)*B<targetR) :=
    lev_actual_shift_obstruction (P:=P) a₂ d n₂ b₂ s t g k hst
      p₂.scaleTop hA₂ hDlim hN₂ hB₂ hmass hsrc hn₂ hb₂ hcng hl
  rcases hType with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at hspan
    have H7 := H 7 1 (by decide) (Eventually.of_forall (fun _ => by norm_num))
      (by norm_num; linarith only [hBcap,hVr,hNR,hc,hAlo,hv0])
    have H6 := H 6 2 (by decide) (Eventually.of_forall (fun _ => by norm_num))
      (by norm_num; linarith only [hBcap,hVr,hNR,hc,hAlo,hv0])
    norm_num at H7 H6
    have H7' := H7.resolve_left (by push_neg; linarith only [hBcap,hVr,hDG,hGr,hc,hNR,hAhi,hu,hv0])
    have H6' := H6.resolve_right (by push_neg; linarith only [hB,hspan,hNR,hu,hAlo])
    linarith only [H7',H6',hBcap,hVr,hNR,hc,hv0,hu,hAhi]
  · norm_num at hspan
    have H7 := H 7 1 (by decide) (Eventually.of_forall (fun _ => by norm_num))
      (by norm_num; linarith only [hBcap,hVr,hNR,hc,hAlo,hv0])
    norm_num at H7
    rcases H7 with h7|h7
    · linarith only [h7,hBcap,hVr,hDG,hGr,hc,hNR,hAhi,hu,hv0]
    · linarith only [h7,hspan,hB,hNR,hu,hAlo]
  · norm_num at hspan
    have H6 := H 6 2 (by decide) (hne₂.mono (fun i HH => by norm_num; omega))
      (by norm_num; linarith only [hBcap,hVr,hNR,hc,hAlo,hv0])
    norm_num at H6
    rcases H6 with h6|h6
    · linarith only [h6,hBcap,hVr,hDG,hGr,hc,hNR,hAhi,huv,hvb]
    · linarith only [h6,hspan,hB,hNR,hu,hAlo]

theorem threeLayers_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hAlo : capR≤4*A) (hAhi : 3*A≤capR) :
    F capR≤1 := by
  have hc : capR=23/5 := rfl
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  by_cases hlo : A≤4/3
  · exact low_three_score F A hT hm hu (by linarith only [hc,hAlo]) hlo
      (hz _ (by linarith only [hAlo]))
  have hlo' := (lt_of_not_ge hlo).le
  by_contra! hbad
  have HM := threeLayer_mass F A hT hz hlo' hAhi hAlo
  have Hfalse : 1-5*A/8<F (capR-2*A) := by linarith only [HM,hbad]
  have hg := threeLayer_gap p n A hn hdiv hN hz hAhi hbad
  have hGr : threeGap A=(capR-A)/2 := rfl
  have hG0 : 0≤threeGap A := by linarith only [hGr,hc,hAhi]
  have hGV : threeGap A≤capR-2*A := by linarith only [hGr,hAhi]
  have hG9 : threeGap A≤9/5 := by linarith only [hGr,hc,hlo']
  have hFG (x : ℝ) (hlo : threeGap A≤x) (hhi : x≤9/5) : F x=F (threeGap A) := by
    exact profile_constant_of_no_selected_open p hG0 hlo (fun b h1 h2 => hg b h1.le (h2.le.trans hhi))
  by_cases hV : capR-2*A≤9/5
  · rw [hFG _ hGV hV] at Hfalse
    exact threeLayers_low_only p n a A hn ha hN hA hlo' hAhi Hfalse
  · have hV' := (lt_of_not_ge hV).le
    have hEq := hFG (9/5) hG9 le_rfl
    by_cases hV0 : F (capR-2*A)≤F (9/5)
    · have hF := le_antisymm hV0 (hm hV')
      rw [hF,hEq] at Hfalse
      exact threeLayers_low_only p n a A hn ha hN hA hlo' hAhi Hfalse
    · exact threeLayers_mixed p n a A hn (hdiv 2 (by decide)) ha hN hA hlo' hEq.symm
        (lt_of_not_ge hV0) Hfalse

end JSP000299.FourthCrossing
