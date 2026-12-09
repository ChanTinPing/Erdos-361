import JSP000299.SecondCrossingGapBands
import JSP000299.LevSelectedShift

open Filter Topology
open scoped Classical

namespace JSP000299.SecondCrossing
open Certificates

/-- Output of the actual first-section analysis at 921/3080. It includes
the *same* integer Lev section with canonical rank one, and the two real
bands to which all remaining profile mass is confined. -/
def CenteredBandsObligation : Prop :=
  ∀ {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n a b : ℕ→ℕ) {A B w s t u : ℝ},
    (∀ᶠ i in atTop, n i∉S i) →
    Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR) →
    Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A) →
    Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) →
    Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) →
    (∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 1) →
    22/13≤A → A≤26/15 → 2/15≤w → w≤34/195 →
    w≤B-A → B-A-w≤1/39 →
    10*A+8*(B-A)+2*w≤targetR → targetR≤11*A+2*(B-A)-2*w →
    33/10≤s → t≤34/9 → u≥76/15 → s<t → t-s≤2/5 → u<capR → capR-u≤17/33 →
    F capR=w+(F t-F s)+(F capR-F u) →
    1<F capR → False

/-- Low three-layer band: stabilize true integer difference parameters,
eliminate the higher types, and transfer seven actual additive gaps. -/
theorem threeLayers_low_of_centered
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ht : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hlo : 3*A≤capR) (hhi : capR≤4*A) (hAlo : 5/3≤A) (hAhi : A≤58/33)
    (hclose : CenteredBandsObligation) : F capR≤1 := by
  have hrow := threeLayer_massBudget F A ht hz hlo hhi hAlo
  by_contra! hbad
  let C := capR
  let N := targetR
  let V := C-2*A
  let w := F V
  have hC : C=307/55 := rfl
  have hT : N=56/3 := rfl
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
    have ha22 : 22/13≤A := by linarith only [Hlane1,Hlane2,hW,hT]
    have ha26 : A≤26/15 := by linarith only [Hlane1,hspan,hW,hT]
    have hw2 : 2/15≤w := by linarith only [ha26,hW]
    have hw34 : w≤34/195 := by linarith only [Hlane1,hspan,ha22,hT]
    have hδ39 : L-w≤1/39 := by linarith only [Hlane1,hW,hT,ha22]
    have hAp : A+L-w≤26/15 := by linarith only [Hlane1,hW,hT,ha26]
    let left (k t : ℝ) : ℝ := (N-k*B+δ)/t
    let right (k t : ℝ) : ℝ := (N-k*A-δ)/t
    let s := right 5 3
    let t := left 4 3
    let u := right 2 3
    have exclude (k j : ℕ) (hk : 2≤k) (hj : 0<j) {x : ℝ}
        (h1 : left k j<x) (h2 : x<right k j) : ¬SelectedLimit S' r x := by
      have jpos : 0<(j:ℝ) := by positivity
      have hl := (div_lt_iff₀ jpos).mp h1
      have hr := (lt_div_iff₀ jpos).mp h2
      have hδ0 : 0≤δ := by linarith only [hδ,hspan]
      exact lev_no_selectedLimit_step_one a' b n' k j 1 (by norm_num; exact hk)
        p'.scaleTop hA' hB' hN' hmass hs hNO
        (by linarith only [hr,hδ0,mul_nonneg (show 0≤(k:ℝ) by positivity) hA0.le])
        (by norm_num; linarith only [hr,hδ,hB_eq]) (by norm_num; linarith only [hl,hδ,hB_eq])
    have s33 : 33/10≤s := by dsimp only [s,right]; linarith only [hδ,hAp,hT,ha26]
    have t34 : t≤34/9 := by dsimp only [t,left]; linarith only [hδ,hB_eq,hT,ha22,hW,hspan]
    have u76 : 76/15≤u := by dsimp only [u,right]; linarith only [hδ,hAp,hT]
    have hst : s<t := by dsimp only [s,t,left,right]; linarith only [hδ,hB_eq,ha22,hw34]
    have hwM : t-s≤2/5 := by dsimp only [s,t,left,right]; linarith only [hδ,hB_eq,ha26,hw2]
    have hwH : C-u≤17/33 := by dsimp only [u,right]; linarith only [hδ,hAp,hT,hC]
    have hVu : V≤s := by dsimp only [V]; linarith only [s33,ha22,hC]
    have htu : t≤u := by linarith only [t34,u76]
    have huC : u<C := by
      dsimp only [u,right]
      linarith only [hδ,hspan,ha22,hT,hC]
    have hs0 : 0≤s := by linarith only [s33]
    have hFt : F t=F u := by
      symm
      apply profile_constant_of_no_selected_open p' (hs0.trans hst.le) htu
      intro x hxl hxr
      by_cases hx4 : x<right 4 3
      · exact exclude 4 3 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hxl)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hx4)
      by_cases hx8 : x<right 8 1
      · have H : left 8 1<right 4 3 := by
          dsimp only [left,right]; linarith only [hδ,hB_eq,hT,Hlane1,Hlane2,hW,hspan]
        exact exclude 8 1 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans_le (le_of_not_gt hx4)))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hx8)
      by_cases hx5 : x<right 5 2
      · have H : left 5 2<right 8 1 := by
          dsimp only [left,right]; linarith only [hδ,hB_eq,hT,Hlane1,Hlane2,hW,hspan]
        exact exclude 5 2 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans_le (le_of_not_gt hx8)))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hx5)
      · have H : left 2 3<right 5 2 := by
          dsimp only [left,right]; linarith only [hδ,hB_eq,hT,Hlane1,Hlane2,hW,hspan]
        exact exclude 2 3 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans_le (le_of_not_gt hx5)))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hxr)
    have hFs : F s=F V := by
      apply profile_constant_of_no_selected_open p' (hA0.trans hAV).le hVu
      intro x hxl hxr
      by_cases hx9 : x<right 9 1
      · have H : left 9 1<V := by
          dsimp only [left,V]; linarith only [hδ,hB_eq,hT,hC,Hlane1,Hlane2,hW,hspan]
        exact exclude 9 1 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans hxl))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hx9)
      by_cases hx7 : x<right 7 2
      · have H : left 7 2<right 9 1 := by
          dsimp only [left,right]; linarith only [hδ,hB_eq,hT,Hlane1,Hlane2,hW,hspan]
        exact exclude 7 2 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans_le (le_of_not_gt hx9)))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hx7)
      · have H : left 5 3<right 7 2 := by
          dsimp only [left,right]; linarith only [hδ,hB_eq,hT,Hlane1,Hlane2,hW,hspan]
        exact exclude 5 3 (by decide) (by decide) (x:=x)
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact (H.trans_le (le_of_not_gt hx7)))
          (by norm_num only [Nat.cast_ofNat,Nat.cast_one]; exact hxr)
    exact hclose p' n' a' b hNO hN' hA' hB' hmass hs ha22 ha26 hw2 hw34 hspan hδ39
      Hlane1 Hlane2 s33 t34 u76 hst hwM huC hwH (by rw [hFt,hFs]; dsimp only [w]; ring) hbad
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

end JSP000299.SecondCrossing
