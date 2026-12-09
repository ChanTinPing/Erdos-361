import JSP000299.ThirdCrossingRows
import JSP000299.LevSelectedWindowLimit
import JSP000299.RepeatedEndpointLimit
import JSP000299.SmallCrossingExceptions67

open Filter Topology
open scoped Classical

namespace JSP000299.ThirdCrossing
open Certificates

/-- The remaining one-layer physical type at the third crossing. The
exact finite source is transported to a common subsequence before its
quotient is taken; all bounds refer to that same source set. -/
def OneLayerQuotientObligation : Prop :=
  ∀ {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n a b : ℕ→ℕ) {A B w : ℝ},
    (∀ᶠ i in atTop, n i∉S i) →
    (∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i) →
    Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR) →
    Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A) →
    Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) →
    Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) →
    (∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 2) →
    (∀ᶠ i in atTop, ∀ x∈S i, a i≤x → x≤b i → x∈P i) →
    1<w → 3*w≤A → 4*A+6*w≤targetR →
    targetR≤5*A+4*(B-A)-6*w → 2*w≤B-A → B≤capR → False

theorem oneLayer_of_quotient
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hhalf : capR≤2*A) (hclose : OneLayerQuotientObligation) : F capR≤1 := by
  let C := capR
  let N := targetR
  let V := C
  let w := F V
  have hC : C=67/12 := rfl
  have hT : N=55/3 := rfl
  have hA0 := ht.positive
  have hFA := hz A le_rfl
  by_contra! hbad
  have hW : 1<w := hbad
  have hAV : A<V := by
    by_contra! H
    have hw := hz V H
    linarith only [hW,show w=F V from rfl,hw]
  have hw0 : 0<w := by linarith only [hW]
  have hF : F A<F V := by rw [hFA]; exact hw0
  have h3w : 3*w≤A := by
    have H := apery_two_threshold_row F ht 3 0 (C:=C) (D:=C)
      (by norm_num [hC]) (by norm_num [hC]) (by norm_num; linarith only [hC,hT,hA0])
    norm_num at H
    unfold aperyMass at H
    rw [hz (C-A) (by linarith only [hhalf]),sub_zero] at H
    exact H
  have hA43 : A<43/12 := by
    have H := repeated_fixedWindow_endpoint_bound p n 4 (by decide) (U:=A) (V:=C)
      hA0 hAV.le hn hN
    rw [hFA,sub_zero] at H
    change 4*w≤ max (N-4*A) (4*C-N) at H
    by_contra! hh
    have H' : max (N-4*A) (4*C-N)≤4 := max_le
      (by linarith only [hT,hh]) (by norm_num [hC,hT])
    linarith only [H.trans H',hW]
  obtain ⟨φ,b,B,g,κ,hφ,hBD,hg,hκ,hspan,hB,hs⟩ :=
    exists_realized_lev_profile_section p a ha hA hA0 hAV hF
  have hφ' := hφ.tendsto_atTop
  let S' := S ∘ φ
  let r := scale ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let v (i : ℕ) := ⌊V*r i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  let L := B-A
  change (g:ℝ)*(κ:ℝ)*(F V-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤B-A at hspan
  have p' : RealizedPrefixLimit S' r F := RealizedPrefixLimit_on_subsequence p hφ
  have hN' : Tendsto (fun i => (n' i:ℝ)/r i) atTop (𝓝 N) := hN.comp hφ'
  have hA' : Tendsto (fun i => (a' i:ℝ)/r i) atTop (𝓝 A) := hA.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  have hdiv (d : ℕ) (h : 0<d) : ∀ᶠ i in atTop, d∣n' i := hφ'.eventually (hd d h)
  have hV : Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 V) :=
    tendsto_floor_mul_div r p'.scaleTop V (hA0.trans hAV).le
  have hact : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hV hAV,p'.scaleTop.eventually
      (eventually_gt_atTop (0:ℝ))] with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hact hav hA' hV
    rw [hFA,sub_zero] at H
    exact H
  change ∀ᶠ i in atTop, LevProfileSection (S' i) (P i) (a' i) (b i) g κ at hs
  have hB' : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) := hB
  have hType : (g=1 ∧ κ=1) ∨ (g=1 ∧ κ=2) ∨ (g=2 ∧ κ=1) := by
    have hprod : g*κ<3 := by
      by_contra! hc'
      have hc'' : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hc'
      have H := mul_le_mul_of_nonneg_right hc'' hw0.le
      linarith only [hspan,hBD,h3w,hW,H,hC]
    have hp1 := Nat.le_mul_of_pos_right g hκ
    have hp2 := Nat.le_mul_of_pos_left κ hg
    have h1 : g≤2 := by omega
    have h2 : κ≤2 := by omega
    interval_cases g <;> interval_cases κ <;> norm_num at *
  let δ : ℝ := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
  have no_fold (k : ℕ) (hk : 2*κ≤k) (hcong : ∀ᶠ i in atTop,
      (g:ℤ)∣(n' i:ℤ)-(k:ℤ)*a' i) : (k:ℝ)*A+δ<N → (k:ℝ)*B-δ≤N := by
    intro hl
    by_contra! hr
    have hZ : Tendsto (fun i : ℕ => ((0:ℕ):ℝ)/r i) atTop (𝓝 (0:ℝ)) := by
      simp only [Nat.cast_zero,zero_div]
      exact tendsto_const_nhds
    have hE := lev_eventually_no_selected_residue_window (S:=S') (P:=P)
      a' b n' (fun _ => 0) (fun _ => 0) k 0 g κ hk p'.scaleTop hA' hB' hZ hZ hN' hmass hs hNO
      (by norm_num [hT]) (by simpa only [Nat.cast_zero,zero_mul,zero_add] using hl)
      (by simpa only [Nat.cast_zero,zero_mul,zero_add] using hr)
    have H : ∀ᶠ i in (atTop : Filter ℕ), False := by
      filter_upwards [hE,hcong] with i h1 h2
      exact h1 0 le_rfl le_rfl (S' i).zero_mem (by simpa using h2)
    obtain ⟨_,hfalse⟩ := H.exists
    exact hfalse
  rcases hType with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hδ : δ=2*(B-A)-2*w := by norm_num [δ]
    norm_num at hspan
    have H4 := no_fold 4 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    have H5 := no_fold 5 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H4 H5
    have H4' := H4 (by linarith only [hδ,hBD,hA43,hW,hC,hT])
    have H5' : N≤5*A+δ := by
      by_contra! hc'
      have h := H5 hc'
      linarith only [h,hδ,hspan,h3w,hW,hT]
    linarith only [H4',H5',hδ,hA43,hW]
  · have hδ : δ=4*(B-A)-6*w := by norm_num [δ] <;> ring
    norm_num at hspan
    have H4 := no_fold 4 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    have H5 := no_fold 5 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H4 H5
    have H4' := H4 (by linarith only [hδ,hBD,hW,hC,hT])
    have H5' : N≤5*A+δ := by
      by_contra! hc'
      have h := H5 hc'
      linarith only [h,hδ,hspan,h3w,hW,hT]
    have hfull : ∀ᶠ i in atTop, ∀ x∈S' i, a' i≤x → x≤b i → x∈P i := by
      filter_upwards [hs] with i hi
      intro x hx hl hz
      have hbV := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi.max_mem).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hz.trans hbV⟩,hx⟩
    exact hclose p' n' a' b hNO hdiv hN' hA' hB' hmass hs hfull hW h3w
      (by linarith only [hδ,H4']) (by linarith only [H5',hδ]) hspan hBD
  · have hδ : δ=2*(B-A)-4*w := by norm_num [δ]
    norm_num at hspan
    have H4 := no_fold 4 (by decide) ((hdiv 2 (by decide)).mono (fun _ hh => by norm_num; omega))
    norm_num at H4
    have H := H4 (by linarith only [hδ,hBD,hA43,hW,hC,hT])
    linarith only [H,hδ,hspan,h3w,hW,hT]

end JSP000299.ThirdCrossing
