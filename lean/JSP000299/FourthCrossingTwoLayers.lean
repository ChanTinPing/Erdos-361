import JSP000299.FourthCrossingLowBands
import JSP000299.LevSelectedShift

open Filter Topology
open scoped Classical
namespace JSP000299.FourthCrossing
open Certificates

/-- Extreme two-layer genuine section at 23/60. Each mixed forbidden
window is backed by the actual finite Lev interval. -/
theorem twoLayers_hard
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hne : ∀ᶠ i in atTop, 2∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hlo : 9/5≤A) (hhi : A≤21/10) (hw : 1-A/3<F (capR-A)) :
    F capR≤1 := by
  let C := capR
  let N := targetR
  let D := C-A
  let w := F D
  have hc : C=23/5 := rfl
  have hnR : N=12 := rfl
  have hD : D=C-A := rfl
  have hA0 : 0<A := by linarith only [hlo]
  have hav : A<D := by linarith only [hD,hc,hhi]
  have hVz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hVz A le_rfl
  have hw' : 1-A/3<w := hw
  have hw0 : 0<w := by linarith only [hw',hhi]
  have hF : F A<F D := by rw [hFA]; exact hw0
  obtain ⟨φ,b,B,g,κ,hφ,hBD,hg,hκ,hspan,hB,hs⟩ :=
    exists_realized_lev_profile_section p a ha hA hA0 hav hF
  have hφ' := hφ.tendsto_atTop
  let S' := S ∘ φ
  let r := scale ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let cut (u : ℝ) (i : ℕ) := ⌊u*r i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (cut D i)).filter (·∈S' i)
  change (g:ℝ)*(κ:ℝ)*(F D-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤B-A at hspan
  have hType : (g=1 ∧ κ=1) ∨ (g=1 ∧ κ=2) ∨ (g=2 ∧ κ=1) := by
    have hprod : g*κ<3 := by
      by_contra! hc'
      have hc'' : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hc'
      have H := mul_le_mul_of_nonneg_right hc'' hw0.le
      linarith only [hspan,hBD,hw',H,hD,hc,hlo]
    have hp1 := Nat.le_mul_of_pos_right g hκ
    have hp2 := Nat.le_mul_of_pos_left κ hg
    have h1 : g≤2 := by omega
    have h2 : κ≤2 := by omega
    interval_cases g <;> interval_cases κ <;> norm_num at *
  have p' : RealizedPrefixLimit S' r F := RealizedPrefixLimit_on_subsequence p hφ
  have hN' : Tendsto (fun i => (n' i:ℝ)/r i) atTop (𝓝 N) := hN.comp hφ'
  have hA' : Tendsto (fun i => (a' i:ℝ)/r i) atTop (𝓝 A) := hA.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  have hNE : ∀ᶠ i in atTop, 2∣n' i := hφ'.eventually hne
  have hcut (x : ℝ) (hx : 0≤x) : Tendsto (fun i => ((cut x i):ℝ)/r i) atTop (𝓝 x) :=
    tendsto_floor_mul_div r p'.scaleTop x hx
  have hact : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hAcut : ∀ᶠ i in atTop, a' i≤cut D i := by
    filter_upwards [hA'.eventually_lt (hcut D (hA0.le.trans hav.le)) hav,
      p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' (cut D) hact hAcut hA'
      (hcut D (hA0.le.trans hav.le))
    rw [hFA,sub_zero] at H
    exact H
  change ∀ᶠ i in atTop, LevProfileSection (S' i) (P i) (a' i) (b i) g κ at hs
  have hB' : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) := hB
  let δ : ℝ := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
  have excludes (k t : ℕ) (hk : 2*κ≤k) (U V : ℝ) (hU : 0≤U) (hV : 0≤V)
      (hW : (t:ℝ)*V<N) (hL : (t:ℝ)*V+(k:ℝ)*A+δ<N)
      (hR : N<(t:ℝ)*U+(k:ℝ)*B-δ) :
      ∀ᶠ i in atTop, ∀ x, cut U i≤x→x≤cut V i→x∈S' i→
        (g:ℤ)∣(n' i:ℤ)-(t:ℤ)*x-(k:ℤ)*a' i → False :=
    lev_eventually_no_selected_residue_window a' b n' (cut U) (cut V) k t g κ hk
      p'.scaleTop hA' hB' (hcut U hU) (hcut V hV) hN' hmass hs hNO hW hL hR
  have no_fold (k : ℕ) (hk : 2*κ≤k) (hcong : ∀ᶠ i in atTop,
      (g:ℤ)∣(n' i:ℤ)-(k:ℤ)*a' i) : (k:ℝ)*A+δ<N → (k:ℝ)*B-δ≤N := by
    intro hl
    by_contra! hr
    have hE := excludes k 0 hk 0 0 le_rfl le_rfl (by norm_num [hnR])
      (by simpa only [Nat.cast_zero,zero_mul,zero_add] using hl)
      (by simpa only [Nat.cast_zero,zero_mul,zero_add] using hr)
    have H : ∀ᶠ i in (atTop : Filter ℕ), False := by
      filter_upwards [hE,hcong] with i h1 h2
      exact h1 0 (by simp [cut]) (Nat.zero_le _) (S' i).zero_mem (by simpa using h2)
    obtain ⟨_,hfalse⟩ := H.exists
    exact hfalse
  rcases hType with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hδ : δ=2*(B-A)-2*w := by norm_num [δ] <;> ring
    norm_num at hspan
    have H5 := no_fold 5 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    have H6 := no_fold 6 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H5 H6
    have h5 := H5 (by linarith only [hδ,hBD,hw',hnR,hD,hhi,hc])
    have h6 : N≤6*A+δ := by
      by_contra! H
      have H' := H6 H
      linarith only [H',hδ,hspan,hw',hnR,hlo]
    have hW : w≤2/5 := by
      by_cases hh : A≤2
      · linarith only [h5,h6,hδ,hnR,hh]
      · have H := repeated_fixedWindow_endpoint_bound p n 5 (by decide) (U:=A) (V:=D)
          hA0 hav.le hn hN
        rw [hFA,sub_zero] at H
        change 5*w≤ max (N-5*A) (5*D-N) at H
        rw [max_eq_left (by linarith only [hD,hc,hnR])] at H
        linarith only [H,hnR,le_of_not_ge hh]
    let u := (N-3*B+δ)/2
    let v := (N-3*A-δ)/2
    let u' := N-4*B+δ
    let v' := N-4*A-δ
    have hU : u<D := by
      dsimp only [u]
      linarith only [hδ,hspan,hw',hD,hc,hnR]
    have hUV : u'<v := by
      dsimp only [u',v]
      linarith only [hδ,hspan,hw',hlo,hnR]
    have hV : 17/5<v' := by
      dsimp only [v']
      linarith only [h5,hδ,hw',hhi,hnR]
    have hd17 : D≤17/5 := by linarith only [hD,hc,hlo]
    have hF : F (17/5)=w := by
      change F (17/5)=F D
      apply profile_constant_of_no_selected_open p' (hA0.trans hav).le hd17
      intro x hx hx'
      by_cases Hx : x<v
      · have hl : u<x := hU.trans hx
        dsimp only [u] at hl
        dsimp only [v] at Hx
        exact lev_no_selectedLimit_step_one a' b n' 3 2 1 (by decide)
          p'.scaleTop hA' hB' hN' hmass hs hNO
          (by norm_num; linarith only [hx',hnR])
          (by norm_num; linarith only [Hx,hδ])
          (by norm_num; linarith only [hl,hδ])
      · have hl : u'<x := hUV.trans_le (le_of_not_gt Hx)
        have hh : x<v' := hx'.trans hV
        dsimp only [u'] at hl
        dsimp only [v'] at hh
        exact lev_no_selectedLimit_step_one a' b n' 4 1 1 (by decide)
          p'.scaleTop hA' hB' hN' hmass hs hNO
          (by norm_num; linarith only [hx',hnR])
          (by norm_num; linarith only [hh,hδ])
          (by norm_num; linarith only [hl,hδ])
    have H := repeated_fixedWindow_endpoint_bound p n 3 (by decide) (U:=17/5) (V:=C)
      (by norm_num) (by norm_num [hc]) hn hN
    change 3*(F C-F (17/5))≤ max (N-3*(17/5)) (3*C-N) at H
    rw [hF] at H
    norm_num [hc,hnR] at H
    change F C≤1
    rw [hc]
    linarith only [H,hW]
  · have hδ : δ=4*(B-A)-6*w := by norm_num [δ] <;> ring
    norm_num at hspan
    have H5 := no_fold 5 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H5
    have h5 := H5 (by linarith only [hδ,hBD,hw',hnR,hD,hlo,hc])
    exact False.elim (by linarith only [h5,hδ,hspan,hw',hnR,hlo])
  · have hδ : δ=2*(B-A)-4*w := by norm_num [δ]
    norm_num at hspan
    have hA'39 : A<39/20 := by linarith only [hspan,hBD,hw',hD,hc]
    have hAO : ∀ᶠ i in atTop, a' i%2=1 := by
      have H5 := excludes 5 0 (by decide) 0 0 le_rfl le_rfl (by norm_num [hnR])
        (by norm_num; linarith only [hδ,hBD,hw',hnR,hD,hA'39,hc])
        (by norm_num; linarith only [hδ,hspan,hw',hnR,hlo])
      filter_upwards [H5,hNE] with i h5 hni
      by_contra! hnai
      have hc' : ((2:ℕ):ℤ)∣(n' i:ℤ)-((0:ℕ):ℤ)*(0:ℤ)-((5:ℕ):ℤ)*a' i := by
        norm_num; omega
      exact h5 0 (by simp [cut]) (Nat.zero_le _) (S' i).zero_mem hc'
    have H6 := no_fold 6 (by decide) (hNE.mono (fun _ h => by norm_num; omega))
    norm_num at H6
    have h6 := H6 (by linarith only [hδ,hBD,hw',hnR,hD,hA'39,hc])
    exact False.elim (by linarith only [h6,hδ,hspan,hw',hnR,hlo])

theorem twoLayers_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hne : ∀ᶠ i in atTop, 2∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (h2 : 2*A≤capR) (h3 : capR≤3*A) : F capR≤1 := by
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hC : capR=23/5 := rfl
  have hTg : targetR=12 := rfl
  by_cases hLow : A≤9/5
  · exact low_two_score F A hT hm hu (by linarith only [hC,h3]) hLow (hz _ (by linarith only [h3]))
  let X := aperyMass F A capR
  let w := F (capR-A)
  have hsum : F capR=X+w := by simp only [X,w,aperyMass,sub_add_cancel]
  have H := apery_two_threshold_row F hT 3 0 (C:=capR) (D:=capR)
      (by norm_num [hC]) (by norm_num [hC]) (by norm_num; linarith only [hC,hTg,hLow])
  norm_num at H
  change 3*X≤A at H
  by_cases hHigh : 21/10≤A
  · have E := repeated_fixedWindow_endpoint_bound p n 5 (by decide) (U:=A) (V:=capR-A)
      hT.positive (by linarith only [h2]) hn hN
    rw [hz A le_rfl,sub_zero] at E
    change 5*w≤ max (targetR-5*A) (5*(capR-A)-targetR) at E
    rw [max_eq_left (by linarith only [hC,hTg])] at E
    linarith only [E,H,hsum,hHigh,hTg]
  by_contra! hBad
  have HW : 1-A/3<w := by linarith only [H,hsum,hBad]
  exact not_lt_of_ge (twoLayers_hard p n a A hn hne ha hN hA (le_of_not_ge hLow) (le_of_not_ge hHigh) HW) hBad

end JSP000299.FourthCrossing
