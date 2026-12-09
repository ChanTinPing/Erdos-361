import JSP000299.ThirdCrossingThreeLayers
import JSP000299.LevSelectedWindowLimit
import JSP000299.ParitySelectedWindows

open Filter Topology
open scoped Classical
namespace JSP000299.ThirdCrossing
open Certificates

/-- The actual residual two-layer range at the second crossing:
integer gcd, integer parity, and finite Lev are kept before taking limits. -/
theorem twoLayers_hard
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hne : ∀ᶠ i in atTop, 2∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hlo : 11/5<A) (hhi : A<251/105) (hw : (3-A)/2<F (gap A))
    (hF4 : F 4=F (gap A)) (hbad : 1<F capR) : False := by
  let D := gap A
  let C := capR
  let N := targetR
  let w := F D
  have hc : C=67/12 := rfl
  have hnR : N=55/3 := rfl
  have hD : D=(N-4*A)/3 := rfl
  have hA0 : 0<A := by linarith only [hlo]
  have hav : A<D := by linarith only [hD,hnR,hhi]
  have hVz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hVz A le_rfl
  have hw' : (3-A)/2<w := hw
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
      linarith only [hspan,hBD,hw',H,hD,hnR,hlo]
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
    have H7 := no_fold 7 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    have H8 := no_fold 8 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H7 H8
    have h7 := H7 (by linarith only [hδ,hBD,hw',hnR,hD,hhi])
    by_cases ha7 : 47/21≤A
    · linarith only [h7,hδ,hspan,hw',hnR,ha7]
    have h8 : N≤8*A+δ := by
      by_contra! h
      have hh := H8 h
      linarith only [hh,hδ,hspan,hw',hlo,hnR]
    linarith only [h7,h8,hδ,hw',ha7,hnR]
  · have hδ : δ=4*(B-A)-6*w := by norm_num [δ] <;> ring
    have H7 := no_fold 7 (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H7
    have h7 := H7 (by linarith only [hδ,hBD,hw',hnR,hD,hhi])
    norm_num at hspan
    linarith only [h7,hδ,hspan,hw',hnR,hlo]
  · have hδ : δ=2*(B-A)-4*w := by norm_num [δ]
    norm_num at hspan
    have hAO : ∀ᶠ i in atTop, a' i%2=1 := by
      have H7 := excludes 7 0 (by decide) 0 0 le_rfl le_rfl (by norm_num [hnR])
        (by norm_num; linarith only [hδ,hBD,hw',hnR,hD,hhi])
        (by norm_num; linarith only [hδ,hspan,hw',hnR,hhi])
      filter_upwards [H7,hNE] with i h7 hni
      by_contra! hnai
      have hc' : ((2:ℕ):ℤ)∣(n' i:ℤ)-((0:ℕ):ℤ)*(0:ℤ)-((7:ℕ):ℤ)*a' i := by
        norm_num; omega
      exact h7 0 (by simp [cut]) (Nat.zero_le _) (S' i).zero_mem hc'
    by_cases hA9 : A≤109/48
    · have H8 := no_fold 8 (by decide) (hNE.mono (fun _ h => by norm_num; omega))
      norm_num at H8
      have h8 := H8 (by linarith only [hδ,hBD,hw',hnR,hD,hA9])
      linarith only [h8,hδ,hspan,hw',hnR]
    have h4C : 4<C := by norm_num [hc]
    have hC0 : 0≤C := by norm_num [hc]
    have H5 := excludes 5 1 (by decide) 4 C (by norm_num) hC0
      (by norm_num [hc,hnR])
      (by norm_num; linarith only [hδ,hBD,hw',hc,hnR,hD,hhi])
      (by norm_num; linarith only [hδ,hspan,hw',hnR,hlo])
    let U (i : ℕ) := (Finset.Icc (cut 4 i) (cut C i)).filter (·∈S' i)
    let V (i : ℕ) := paritySelectedWindow (S' i) (cut 4 i) (cut C i) 0
    have hincl : ∀ᶠ i in atTop, U i⊆V i := by
      filter_upwards [H5,hNE,hAO] with i Hi hni hai
      intro x hx
      obtain ⟨hInt,hX⟩ := Finset.mem_filter.mp hx
      obtain ⟨hL,hR⟩ := Finset.mem_Icc.mp hInt
      by_cases hp : x%2=0
      · exact Finset.mem_filter.mpr ⟨hInt,hX,hp⟩
      have hc' : ((2:ℕ):ℤ)∣(n' i:ℤ)-((1:ℕ):ℤ)*(x:ℤ)-((5:ℕ):ℤ)*a' i := by
        norm_num; omega
      exact (Hi x hL hR hX hc').elim
    have hRpos := p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
    have hmono : ∀ᶠ i in atTop, cut 4 i≤cut C i :=
      hRpos.mono (fun _ hi => Nat.floor_mono (mul_le_mul_of_nonneg_right h4C.le hi.le))
    have hpos : ∀ᶠ i in atTop, 0<cut 4 i := by
      filter_upwards [(hcut 4 (by norm_num)).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<4))]
        with i hi
      by_contra! h0
      simp only [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,zero_div,lt_self_iff_false] at hi
    let ε : ℝ := 1/1000
    have he : ε=1/1000 := rfl
    have hε : 0<ε := by norm_num [he]
    have Hcap := eventually_paritySelectedWindow_endpoint S' r (cut 4) (cut C) n' 0 4
      (by decide) (by decide) p'.scaleTop (hcut 4 (by norm_num)) (hcut C hC0) hN' hmono hNO hNE
      (Eventually.of_forall (fun _ => by omega)) ε hε
    have HU := tendsto_semigroup_closedWindow_of_prefixLimit p' (cut 4) (cut C)
      hpos hmono (hcut 4 (by norm_num)) (hcut C hC0)
    have HU' : ∀ᶠ i in atTop, 4*((U i).card:ℝ)/r i≤(4*C-N)/2+ε := by
      filter_upwards [hincl,Hcap,hRpos] with i his Hc hir
      change 4*(((V i).card:ℝ)/r i)≤max (N-4*4) (4*C-N)/2+ε at Hc
      rw [max_eq_right (by norm_num [hc,hnR])] at Hc
      have H : ((U i).card:ℝ)≤(V i).card := by exact_mod_cast Finset.card_le_card his
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H hir.le) (by norm_num)).trans Hc
    have Hup := le_of_tendsto (HU.const_mul (4:ℝ)) (HU'.mono (fun _ hh => by simpa only [mul_div_assoc] using hh))
    have h4 : F 4=w := hF4
    change 4*(F C-F 4)≤(4*C-N)/2+ε at Hup
    change 1<F C at hbad
    linarith only [Hup,h4,hspan,hBD,hD,hc,hnR,lt_of_not_ge hA9,hbad,he]

theorem twoLayer_rows (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0) (hlo : 2*A≤capR) (hhi : capR≤3*A) :
    (A≤11/5 → F capR≤1) ∧ (2≤A → F capR≤A/3+2*F (capR-A)/3) := by
  let X := aperyMass F A capR
  let Y := F (capR-A)
  have hy : aperyMass F A (capR-A)=Y := by
    rw [aperyMass,hz (capR-A-A) (by linarith),sub_zero]
  have hsum : F capR=X+Y := by simp only [X,Y,aperyMass,sub_add_cancel]
  have row (u v : ℕ) (h : (u:ℝ)*capR+(v:ℝ)*(capR-A)≤targetR+A) :
      (u:ℝ)*X+(v:ℝ)*Y≤A := by
    have H := apery_two_threshold_row F ht u v (C:=capR) (D:=capR-A) (by norm_num [capR])
      (by linarith only [hlo,ht.positive]) h
    change (u:ℝ)*X+(v:ℝ)*aperyMass F A (capR-A)≤A at H
    rwa [hy] at H
  have H₁ (hA : 2≤A) : 3*X+Y≤A := by
    have HC := row 3 1 (by norm_num [capR,targetR]; linarith only [hA])
    norm_num at HC
    exact HC
  constructor
  · intro ha
    rw [hsum]
    by_cases hβ : A≤2
    · have H₂ := row 2 2 (by norm_num [capR,targetR]; norm_num [capR] at hhi; linarith)
      norm_num at H₂
      linarith only [H₂,hβ]
    · have H₂ := row 1 4 (by norm_num [capR,targetR]; linarith only [le_of_not_ge hβ])
      norm_num at H₂
      linarith only [H₁ (le_of_not_ge hβ),H₂,ha]
  · intro hA
    change F capR≤A/3+2*Y/3
    rw [hsum]
    linarith only [H₁ hA]

/-- At the second crossing, the genuine two-layer regime is closed
except for a short true window whose odd/even treatment is a callback. -/
theorem twoLayers_outer_from_residual
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 2*A≤capR) (hhi : capR≤3*A)
    (hres : 11/5<A → A<251/105 → (3-A)/2<F (gap A) → F 4=F (gap A) → 1<F capR → False) :
    F capR≤1 := by
  have hrows := twoLayer_rows F A ht hz hlo hhi
  by_cases hLow : A≤11/5
  · exact hrows.1 hLow
  by_contra! hbad
  let D := gap A
  have hD : D=(targetR-4*A)/3 := rfl
  have hC : capR=67/12 := rfl
  have hT : targetR=55/3 := rfl
  have hGap : 0<D := by linarith only [hD,hC,hT,hlo]
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hG := not_selected_in_gap p n A hn hd hN hz hu hbad hGap
  have hA8 : A<55/21 := by
    by_contra! h
    exact hG A (by linarith only [hD,hT,h]) (by linarith only [hlo,hC])
      (SelectedLimit_of_tendsto a ha hA)
  have hD4 : D≤4 := by linarith only [hD,hT,hLow]
  have hF4 : F 4=F D := by
    apply profile_constant_of_no_selected_open p hGap.le hD4
    exact fun x h1 h2 => hG x h1.le h2.le
  have hF : F (capR-A)=F D := by
    apply profile_constant_of_no_selected_open p hGap.le (by linarith only [hD,hT,hC,hLow])
    exact fun x h1 h2 => hG x h1.le (by linarith only [h2,hC,hLow])
  have Hrow := hrows.2 (by linarith only [le_of_not_ge hLow])
  rw [hF] at Hrow
  have hmass : (3-A)/2<F D := by linarith only [Hrow,hbad]
  by_cases hHi : 251/105≤A
  · have H := repeated_fixedWindow_endpoint_bound p n 7 (by decide) (U:=A) (V:=D)
      ht.positive (by linarith only [hD,hT,hA8]) hn hN
    rw [hz A le_rfl,sub_zero] at H
    change 7*F D≤max (targetR-7*A) (7*D-targetR) at H
    rw [max_eq_right (by linarith only [hD,hT,hA8] : targetR-7*A≤7*D-targetR)] at H
    linarith only [H,Hrow,hHi,hbad,hD,hT]
  · exact hres (lt_of_not_ge hLow) (lt_of_not_ge hHi) hmass hF4 hbad


end JSP000299.ThirdCrossing
