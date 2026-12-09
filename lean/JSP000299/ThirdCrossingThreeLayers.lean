import JSP000299.ThirdCrossingRows
import JSP000299.AdjustableGapLimit
import JSP000299.TwoWindowGapLimit
import JSP000299.SmallCrossingExceptions67
import JSP000299.LevSelectedWindowLimit

open Filter Topology
open scoped Classical
namespace JSP000299.ThirdCrossing
open Certificates

noncomputable def gap (a : ℝ) : ℝ := (targetR-4*a)/3

theorem not_selected_in_gap
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hz : ∀ t≤A, F t=0) (hu : ∀ s t:ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F capR) (hGap : 0<gap A) :
    ∀ x, gap A≤x→x≤4→¬SelectedLimit S scale x := by
  intro x hx hx'
  apply no_selectedLimit_of_adjustable_cap_test p n 4 (by decide)
    (by norm_num [targetR]) (by norm_num [capR]) (by norm_num [targetR,capR])
    hn hd hN hz hu hbad (hGap.trans_le hx)
  · norm_num; exact hx'
  · unfold gap at hx
    norm_num
    linarith only [hx]

/-- Genuine row `(2,2,0)` used before the three-band rigidity stage. -/
theorem threeLayer_massBudget (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0) (hlo : 3*A≤capR) (hhi : capR≤4*A) (hA : 8/5≤A) :
    F capR≤A/2+F (capR-2*A) := by
  have H := apery_two_threshold_row F ht 2 2 (C:=capR) (D:=capR-A)
    (by norm_num [capR]) (by linarith) (by norm_num [capR,targetR]; linarith)
  norm_num only [Nat.cast_ofNat] at H
  unfold aperyMass at H
  rw [show capR-A-A=capR-2*A by ring] at H
  linarith only [H]

/-- The high three-layer band at 921/3080, via the same genuine
selected support-edge geometry as 7/30. -/
theorem threeLayer_high
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 3*A≤capR) (hhi : capR≤4*A) (hAtop : 56/33≤A) :
    F capR≤1 := by
  obtain ⟨hmono,_,hu⟩ := realized_standard_prefix_bounds p
  have hB := threeLayer_massBudget F A ht hz hlo hhi (by linarith only [hAtop])
  let D := gap A
  let V := capR-2*A
  have hD : D=(targetR-4*A)/3 := rfl
  have hC : capR=67/12 := rfl
  have hT : targetR=55/3 := rfl
  have hA0 : 0<A := by linarith only [hAtop]
  by_contra! hbad
  have hGap : 0<D := by linarith only [hD,hT,hC,hlo]
  have hG := not_selected_in_gap p n A hn hd hN hz hu hbad hGap
  have hA11 : A < 11/6 := by
    by_contra! hc'
    have HS : SelectedLimit S scale (A+A) := by
      rw [show A+A=2*A by ring]
      exact (SelectedLimit_of_tendsto a ha hA).twice
    exact hG (A+A) (by linarith only [hc',hT,hD])
      (by linarith only [hlo,hC]) HS
  have hlow : A≤D/2 := by linarith only [hD,hT,hA11]
  have hW : F V≤1-A/2 := by
    by_cases hV : V≤D/2
    · have H := repeated_fixedWindow_endpoint_bound p n 10 (by decide) (U:=A) (V:=D/2)
        hA0 hlow hn hN
      rw [hz A le_rfl,sub_zero] at H
      change 10*F (D/2)≤max (targetR-10*A) (10*(D/2)-targetR) at H
      rw [max_eq_left (by linarith only [hD,hT,hA11] :
        10*(D/2)-targetR≤targetR-10*A)] at H
      linarith only [hmono hV,H,hT,hAtop]
    · by_contra! hbig
      have hgap := not_selected_in_gap p n A hn hd hN hz hu hbad hGap
      have H := twoWindow_gap_mass_upper p n a 10 (by decide)
        (A:=A) (D:=D) (U:=2) (V:=V) hA0 hlow (le_of_not_ge hV)
        hN hn ha hA (hz A le_rfl) (by norm_num; exact hgap)
        (by dsimp only [V]; norm_num; linarith only [hC,hAtop])
        (by norm_num; linarith only [hD,hT,hAtop])
        (by norm_num; linarith only [hD,hT,hAtop])
      norm_num only [Nat.cast_ofNat] at H
      rw [max_eq_left (by linarith only [hD,hT,hA11] :
        10*(D/2)-targetR≤targetR-10*A)] at H
      apply not_le_of_gt hbig
      exact H.trans (max_le (by linarith only [hT,hAtop])
        (by linarith only [hD,hT,hAtop]))
  change F capR≤A/2+F V at hB
  linarith only [hB,hW,hbad]

/-- Low three-layer band: stabilize true integer difference parameters,
eliminate the higher types, and transfer seven actual additive gaps. -/
theorem threeLayers_low
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 3*A≤capR) (hhi : capR≤4*A) (hAlo : 8/5≤A) (hAhi : A≤56/33) : F capR≤1 := by
  have hrow := threeLayer_massBudget F A ht hz hlo hhi hAlo
  by_contra! hbad
  let C := capR
  let N := targetR
  let V := C-2*A
  let w := F V
  have hC : C=67/12 := rfl
  have hT : N=55/3 := rfl
  have hA0 : 0<A := by linarith only [hAlo]
  have hAV : A<V := by dsimp only [V]; linarith only [hAhi,hC]
  have hFA := hz A le_rfl
  have hW : 1-A/2<w := by
    change F C≤A/2+w at hrow
    change 1<F C at hbad
    linarith only [hrow,hbad]
  have hw0 : 0<w := by linarith only [hW,hAhi]
  have hF : F A<F V := by rw [hFA]; exact hw0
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
  change (g:ℝ)*(κ:ℝ)*(F V-F A)≤L at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤L at hspan
  have hL : L≤C-3*A := by
    dsimp only [L]
    dsimp only [V] at hBD
    linarith only [hBD]
  have hType : (g=1 ∧ κ=1) ∨ (g=1 ∧ κ=2) ∨ (g=1 ∧ κ=3) ∨
      (g=2 ∧ κ=1) ∨ (g=3 ∧ κ=1) := by
    have hprod : g*κ<4 := by
      by_contra! hc'
      have hc'' : (4:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hc'
      have H := mul_le_mul_of_nonneg_right hc'' hw0.le
      linarith only [hspan,hL,hC,hW,H,hAlo]
    have hp1 := Nat.le_mul_of_pos_right g hκ
    have hp2 := Nat.le_mul_of_pos_left κ hg
    have h1 : g≤3 := by omega
    have h2 : κ≤3 := by omega
    interval_cases g <;> interval_cases κ <;> norm_num at *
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
  rcases hType with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hδ : δ=2*(L-w) := by simp [δ,L]; ring
    norm_num at hspan
    have hB_eq : B=A+L := by dsimp only [L]; ring
    have H10 := no_fold 10 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    have H11 := no_fold 11 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H10 H11
    have Hlane1 : 10*A+8*L+2*w≤N := by
      have HH := H10 (by linarith only [hδ,hL,hC,hT,hW,hAhi])
      linarith only [HH,hδ,hB_eq]
    have Hlane2 : N≤11*A+2*L-2*w := by
      by_contra! hc'
      have HH := H11 (by linarith only [hc',hδ])
      linarith only [HH,hB_eq,hδ,hW,hspan,hAlo,hT]
    linarith only [Hlane1,Hlane2,hW,hspan,hT]
  · have hδ : δ=4*L-6*w := by norm_num [δ,L] <;> ring
    norm_num at hspan
    have H := no_fold 10 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H
    have H' := H (by linarith only [hδ,hL,hW,hAhi,hC,hT])
    dsimp only [L] at hδ hspan
    linarith only [H',hδ,hspan,hW,hAlo,hAhi,hT]
  · have hδ : δ=6*L-12*w := by norm_num [δ,L] <;> ring
    norm_num at hspan
    have H := no_fold 10 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H
    have H' := H (by linarith only [hδ,hL,hW,hAlo,hC,hT])
    dsimp only [L] at hδ hspan
    linarith only [H',hδ,hspan,hW,hAlo,hAhi,hT]
  · have hδ : δ=2*L-4*w := by norm_num [δ,L] <;> ring
    norm_num at hspan
    have H := no_fold 10 (by decide) ((hdiv 2 (by decide)).mono (fun _ hh => by norm_num; omega))
    norm_num at H
    have H' := H (by linarith only [hδ,hL,hW,hAhi,hC,hT])
    dsimp only [L] at hδ hspan
    linarith only [H',hδ,hspan,hW,hT]
  · have hδ : δ=2*L-6*w := by norm_num [δ,L] <;> ring
    norm_num at hspan
    have H := no_fold 9 (by decide) ((hdiv 3 (by decide)).mono (fun _ hh => by norm_num; omega))
    norm_num at H
    have H' := H (by linarith only [hδ,hL,hW,hAhi,hC,hT])
    dsimp only [L] at hδ hspan
    linarith only [H',hδ,hspan,hW,hAhi,hT]

end JSP000299.ThirdCrossing
