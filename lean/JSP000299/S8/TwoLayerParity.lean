import JSP000299.S8.OneTwoRows
import JSP000299.LevSelectedWindowLimit
import JSP000299.ParitySelectedWindows

open Filter Topology
open scoped Classical
namespace JSP000299.S8
open Certificates

/-- Close the nontrivial odd-minimum branch of the middle two-layer
range using the still-separate even and odd parts of the actual upper
integer window. The two strict margins below move only fixed endpoints. -/
theorem twoLayer_odd_upper
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (a b n : ℕ→ℕ) {A B w : ℝ}
    (h0 : 8/5≤A) (h1 : A≤40/21) (hB : B≤twoGap A)
    (hW : 2-A<w) (hSpan : 2*w≤B-A) (h3 : F 3=w)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hBlim : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hn : ∀ᶠ i in atTop,n i∉S i) (hne : ∀ᶠ i in atTop,2∣n i)
    (hao : ∀ᶠ i in atTop,¬2∣a i)
    (hsrc : ∀ᶠ i in atTop,LevProfileSection (S i) (P i) (a i) (b i) 2 1) :
    F capR≤1 := by
  let U := max 3 (3*A-2+1/100)
  let V := min capR (8-2*A-1/100)
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have hGap : twoGap A=(targetR-3*A)/2 := rfl
  have hU0 : 3≤U := le_max_left _ _
  have hU' : 3*A-2+1/100≤U := le_max_right _ _
  have hV0 : V≤capR := min_le_left _ _
  have hV' : V≤8-2*A-1/100 := min_le_right _ _
  have hUV : U≤V := by
    dsimp only [U,V]
    apply le_min <;> apply max_le <;> linarith only [h0,h1,hc]
  let l (t : ℝ) (i : ℕ) := ⌊t*r i⌋₊
  have ht (t : ℝ) (hh : 0≤t) : Tendsto (fun i => ((l t i:ℕ):ℝ)/r i) atTop (𝓝 t) :=
    tendsto_floor_mul_div r p.scaleTop t hh
  have h3p : (0:ℝ)<3 := by norm_num
  have hUp : (0:ℝ)<U := h3p.trans_le hU0
  have hVp : (0:ℝ)<V := hUp.trans_le hUV
  have hCp : (0:ℝ)<capR := hVp.trans_le hV0
  have hR := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hle (s t : ℝ) (h : s≤t) : ∀ᶠ i in atTop,l s i≤l t i :=
    hR.mono (fun _ hh=>Nat.floor_mono (mul_le_mul_of_nonneg_right h hh.le))
  have hPos : ∀ᶠ i in atTop,0<l 3 i := by
    filter_upwards [(ht 3 h3p.le).eventually (lt_mem_nhds h3p)] with i hi
    by_contra! H
    change 0<(l 3 i:ℝ)/r i at hi
    rw [Nat.eq_zero_of_le_zero H] at hi
    norm_num at hi
  have hWindow := lev_eventually_no_selected_residue_window (P:=P) a b n (l U) (l V) 3 1 2 1
    (by decide) p.scaleTop hA hBlim (ht U hUp.le) (ht V hVp.le) hN hP hsrc hn
    (by norm_num; linarith only [hV0,hc,hnR])
    (by norm_num; linarith only [hGap,hB,hW,hV',hnR])
    (by norm_num; linarith only [hSpan,hW,hU',hnR])
  have hOdd : ∀ᶠ i in atTop,∀ x, l U i≤x→x≤l V i→x∈S i→x%2=1→False := by
    filter_upwards [hWindow,hne,hao] with i hi hni hei
    intro x hx hx' hs hxodd
    apply hi x hx hx' hs
    norm_num
    omega
  have E := eventually_paritySelectedWindow_endpoint_of_mul_even S r (l 3) (l capR) n 0 3
    (by decide) (by decide) p.scaleTop (ht 3 h3p.le) (ht capR hCp.le) hN
    (hle 3 capR (hU0.trans (hUV.trans hV0))) hn hne (Eventually.of_forall (fun _=>by simp))
    (1/1000) (by norm_num)
  change ∀ᶠ i in atTop, (3:ℝ)*(((paritySelectedWindow (S i) (l 3 i) (l capR i) 0).card:ℝ)/r i)
    ≤ max (targetR-3*3) (3*capR-targetR)/2+1/1000 at E
  rw [max_eq_right (by norm_num [hc,hnR])] at E
  have O₁ := eventually_paritySelectedWindow_width S r (l 3) (l U) 1
    p.scaleTop (ht 3 h3p.le) (ht U hUp.le) (hle 3 U hU0) (1/1000) (by norm_num)
  have O₂ := eventually_paritySelectedWindow_width S r (l V) (l capR) 1
    p.scaleTop (ht V hVp.le) (ht capR hCp.le) (hle V capR hV0) (1/1000) (by norm_num)
  let W (i : ℕ) := (Finset.Icc (l 3 i) (l capR i)).filter (·∈S i)
  have HMass : Tendsto (fun i => ((W i).card:ℝ)/r i) atTop (𝓝 (F capR-F 3)) :=
    tendsto_semigroup_closedWindow_of_prefixLimit p (l 3) (l capR) hPos
      (hle 3 capR (hU0.trans (hUV.trans hV0))) (ht 3 h3p.le) (ht capR hCp.le)
  have hUpper : F capR-F 3≤(3*capR-targetR)/6+(U-3)/2+(capR-V)/2+7/3000 := by
    apply le_of_tendsto_of_tendsto HMass tendsto_const_nhds
    filter_upwards [E,O₁,O₂,hOdd,hR] with i he hlo hhi hnoj hri
    let e := paritySelectedWindow (S i) (l 3 i) (l capR i) 0
    let q := paritySelectedWindow (S i) (l 3 i) (l U i) 1
    let s := paritySelectedWindow (S i) (l V i) (l capR i) 1
    have HS : W i⊆e ∪ q ∪ s := by
      intro x hx
      obtain ⟨hx0,hx1⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hs :=
        (Finset.mem_filter.mp hx).2
      by_cases H : x%2=0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0,hx1⟩,hs,H⟩))
      · have h1 : x%2=1 := by omega
        by_cases hxU : x≤l U i
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0,hxU⟩,hs,h1⟩))
        · have hxV : l V i≤x := by
            by_contra! Hlt
            exact hnoj x (lt_of_not_ge hxU).le Hlt.le hs h1
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxV,hx1⟩,hs,h1⟩)
    have hCard : (W i).card≤e.card+q.card+s.card :=
      (Finset.card_le_card HS).trans ((Finset.card_union_le (e ∪ q) s).trans
        (Nat.add_le_add_right (Finset.card_union_le e q) _))
    have hRCard : ((W i).card:ℝ)≤(e.card:ℝ)+(q.card:ℝ)+(s.card:ℝ) := by exact_mod_cast hCard
    have hDiv := div_le_div_of_nonneg_right hRCard hri.le
    rw [add_div,add_div] at hDiv
    change 3*((e.card:ℝ)/r i)≤_ at he
    change (q.card:ℝ)/r i≤_ at hlo
    change (s.card:ℝ)/r i≤_ at hhi
    exact (by linarith only [hDiv,he,hlo,hhi] :
      ((W i).card:ℝ)/r i≤(3*capR-targetR)/6+(U-3)/2+(capR-V)/2+7/3000)
  have H₁ : U-3≤max 0 (3*A-5)+1/100 := by
    have H : U≤3+max 0 (3*A-5)+1/100 := by
      dsimp only [U]
      apply max_le
      · linarith only [le_max_left 0 (3*A-5)]
      · linarith only [le_max_right 0 (3*A-5)]
    linarith only [H]
  have H₂ : capR-V≤max 0 (capR-8+2*A)+1/100 := by
    have H : capR-max 0 (capR-8+2*A)-1/100≤V := by
      dsimp only [V]
      apply le_min
      · linarith only [le_max_left 0 (capR-8+2*A)]
      · linarith only [le_max_right 0 (capR-8+2*A)]
    linarith only [H]
  rw [h3] at hUpper
  rcases le_total (3*A-5) 0 with h41|h41 <;>
  rcases le_total (capR-8+2*A) 0 with h42|h42
  · rw [max_eq_left h41] at H₁; rw [max_eq_left h42] at H₂
    linarith only [H₁,H₂,hUpper,hSpan,hB,hGap,h0,hnR,hc]
  · rw [max_eq_left h41] at H₁; rw [max_eq_right h42] at H₂
    linarith only [H₁,H₂,hUpper,hSpan,hB,hGap,h0,h1,hnR,hc]
  · rw [max_eq_right h41] at H₁; rw [max_eq_left h42] at H₂
    linarith only [H₁,H₂,hUpper,hSpan,hB,hGap,h1,hnR,hc]
  · rw [max_eq_right h41] at H₁; rw [max_eq_right h42] at H₂
    linarith only [H₁,H₂,hUpper,hSpan,hB,hGap,h1,hnR,hc]

end JSP000299.S8
