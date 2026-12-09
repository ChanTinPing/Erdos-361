import JSP000299.FirstCrossingStructure
import JSP000299.ParitySelectedWindows

open Filter Topology
open scoped Classical
namespace JSP000299

/-- The genuine odd rank-two residue case closes by four actual excluded
windows and three remaining parity pieces. All rounding is by a single
moving natural cutoff operator; finite-set inclusion precedes division. -/
theorem firstCrossing_oddResidual : FirstCrossingOddResidual := by
  intro S P scale F p a b n A B w h hA hB hN hP hsrc hn hne hao hw hspan
  let C := firstCrossC
  let D := 2*(B-A)-4*w
  let R := (20-4*A-D)/2
  let L := 20-5*B+D
  let ε : ℝ := 1/1000
  let U := C-A
  let R' := R-ε
  let L' := L+ε
  let G := max R' L'
  let cut (v : ℝ) (i : ℕ) := ⌊v*scale i⌋₊
  have hC : C=79/14 := rfl
  have hD : D=2*(B-A)-4*w := rfl
  have hR : R=(20-4*A-D)/2 := rfl
  have hL : L=20-5*B+D := rfl
  have hR' : R'=R-ε := rfl
  have hL' : L'=L+ε := rfl
  have he : ε=1/1000 := rfl
  have hε : 0<ε := by norm_num [he]
  have hlo := h.a_lo
  have hhi := h.a_hi
  have hB' := h.b_hi
  have hmass := h.mass
  have hD0 : 0≤D := by linarith only [hD,hspan]
  have hDmax : D≤37/7-2*A := by linarith only [hD,hB',hmass,hC]
  have hR4 : 4≤R' := by dsimp only [R',R,ε]; linarith only [hDmax,hhi]
  have hL0 : 0≤L' := by
    dsimp only [L',L,ε]
    have H : B≤(79:ℝ)/14-A := by simpa only [firstCrossC] using hB'
    linarith only [H,hlo,hD0]
  have hU0 : 0<U := by dsimp only [U]; linarith only [hhi,hC]
  have hU3 : U≤11/3 := by dsimp only [U]; linarith only [hlo,hC]
  have hG0 : 0≤G := (by linarith : 0≤R').trans (le_max_left _ _)
  have hs := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hcut (x : ℝ) (hx : 0≤x) : Tendsto (fun i => (cut x i:ℝ)/scale i) atTop (𝓝 x) :=
    tendsto_floor_mul_div scale p.scaleTop x hx
  have monoCut {u v : ℝ} (h : u≤v) : ∀ᶠ i in atTop, cut u i≤cut v i :=
    hs.mono (fun i hi => Nat.floor_mono (mul_le_mul_of_nonneg_right h hi.le))
  have exclude (u v : ℝ) (k t : ℕ) (hk : 2≤k) (hu : 0≤u) (hv : 0≤v)
      (hW : (t:ℝ)*v<20) (hlo : (t:ℝ)*v+(k:ℝ)*A+D<20)
      (hhi : 20<(t:ℝ)*u+(k:ℝ)*B-D) :
      ∀ᶠ i in atTop, ∀ x, cut u i≤x→x≤cut v i→x∈S i→
        (2:ℤ)∣(n i:ℤ)-(t:ℤ)*x-(k:ℤ)*a i → False :=
    lev_eventually_no_selected_residue_window a b n (cut u) (cut v) k t 2 1 (by omega)
      p.scaleTop hA hB (hcut u hu) (hcut v hv) hN hP hsrc hn hW
      (by norm_num; linarith only [hlo,hD]) (by norm_num; linarith only [hhi,hD])
  have hE := h.g2_even_window hspan
  have exE := exclude U (61/14) 6 1 (by decide) hU0.le (by norm_num) (by norm_num)
    (by norm_num; linarith only [hD,hE.1]) (by norm_num; linarith only [hD,hE.2])
  have hO := h.g2_odd_windows hspan
  dsimp only at hO
  have exO3 := exclude (11/3) 4 3 3 (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith only [hD,hO.2.1]) (by norm_num; linarith only [hD,hO.1])
  have exO4 := exclude 4 R' 4 2 (by decide) (by norm_num) (by linarith)
    (by norm_num; linarith only [hD0,hR,hR',hlo,hε])
    (by norm_num; linarith only [hR,hR',hε])
    (by norm_num; linarith only [hD,hO.2.2.1])
  have exO5 := exclude L' C 5 1 (by decide) hL0 (by norm_num [hC]) (by norm_num [hC])
    (by norm_num; linarith only [hD,hO.2.2.2.2.2.1])
    (by norm_num; linarith only [hL,hL',hε])
  let Above (i : ℕ) := (Finset.Icc (cut U i) (cut C i)).filter (·∈S i)
  let E (i : ℕ) := paritySelectedWindow (S i) (cut (61/14) i) (cut C i) 0
  let O (i : ℕ) := paritySelectedWindow (S i) (cut U i) (cut (11/3) i) 1
  let Gp (i : ℕ) := paritySelectedWindow (S i) (cut R' i) (cut G i) 1
  have hincl : ∀ᶠ i in atTop, Above i⊆E i∪(O i∪Gp i) := by
    filter_upwards [exE,exO3,exO4,exO5,hne,hao,
      monoCut (show R'≤G from le_max_left _ _),monoCut (show L'≤G from le_max_right _ _)]
      with i e o3 o4 o5 hei hai hR'G hL'G
    intro x hx
    obtain ⟨hxx,hxs⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo',hhi'⟩ := Finset.mem_Icc.mp hxx
    by_cases hpar : x%2=0
    · have ha₁ : cut (61/14) i≤x := by
        by_contra! hContra
        have hc : (2:ℤ)∣(n i:ℤ)-(1:ℤ)*x-(6:ℤ)*a i := by omega
        exact e x hlo' hContra.le hxs hc
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha₁,hhi'⟩,hxs,hpar⟩))
    have hp : x%2=1 := by omega
    by_cases hxlo : x≤cut (11/3) i
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo',hxlo⟩,hxs,hp⟩))))
    have hx4 : cut 4 i<x := by
      by_contra! hh
      have hCong : (2:ℤ)∣(n i:ℤ)-(3:ℤ)*x-(3:ℤ)*a i := by omega
      exact o3 x (le_of_not_ge hxlo) hh hxs hCong
    have hxR : cut R' i<x := by
      by_contra! hh
      have hCong : (2:ℤ)∣(n i:ℤ)-(2:ℤ)*x-(4:ℤ)*a i := by omega
      exact o4 x hx4.le hh hxs hCong
    have hxG : x≤cut G i := by
      by_contra! hh
      have hCong : (2:ℤ)∣(n i:ℤ)-(1:ℤ)*x-(5:ℤ)*a i := by omega
      exact o5 x (hL'G.trans hh.le) hhi' hxs hCong
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxR.le,hxG⟩,hxs,hp⟩))))
  have hlarge : ∀ᶠ i in atTop, 6≤n i := by
    filter_upwards [hN.eventually (lt_mem_nhds (show (1:ℝ)<20 by norm_num)),
      p.scaleTop.eventually (eventually_ge_atTop (6:ℝ))] with i hi hsi
    have hnR : (6:ℝ)≤(n i:ℝ) := by
      have HH := (lt_div_iff₀ (show 0<scale i by linarith)).mp hi
      linarith
    exact_mod_cast hnR
  have hEcard := eventually_paritySelectedWindow_endpoint S scale (cut (61/14)) (cut C) n 0 4
    (by decide) (by decide) p.scaleTop (hcut _ (by norm_num)) (hcut _ (by norm_num [hC])) hN
    (monoCut (by norm_num [hC])) hn hne (Eventually.of_forall (fun _ => by omega)) ε hε
  have hOcard := eventually_paritySelectedWindow_endpoint S scale (cut U) (cut (11/3)) n 1 6
    (by decide) (by decide) p.scaleTop (hcut _ hU0.le) (hcut _ (by norm_num)) hN
    (monoCut hU3) hn hne (hlarge.mono (fun _ h => by omega)) ε hε
  have hGcard := eventually_paritySelectedWindow_width S scale (cut R') (cut G) 1 p.scaleTop
    (hcut _ (by linarith)) (hcut _ hG0) (monoCut (le_max_left _ _)) ε hε
  have hcapE : max (20-(4:ℝ)*(61/14)) (4*C-20)/2=(C-5)*2 := by norm_num [hC]
  have hcapO : max (20-6*U) (6*(11/3)-20)/2≤1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply max_le
    · dsimp only [U]; linarith only [hC,hhi]
    · norm_num
  have hcapG : G-R'≤max 0 (2*A-5)+2*ε := by
    dsimp only [G]
    by_cases h : R'≤L'
    · rw [max_eq_right h]
      have H := le_max_right (0:ℝ) (2*A-5)
      linarith only [hD,hR,hL,hR',hL',hO.2.2.2.2.2.2,H]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith only [le_max_left (0:ℝ) (2*A-5),hε]
  have hAll : ∀ᶠ i in atTop, ((Above i).card:ℝ)/scale i≤
      (C-5)/2+1/6+max 0 (2*A-5)/2+4*ε := by
    filter_upwards [hincl,hEcard,hOcard,hGcard,hs] with i hi hE hO hGp hpos
    have hcardN := (Finset.card_le_card hi).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcard : ((Above i).card:ℝ)≤((E i).card:ℝ)+(((O i).card:ℝ)+((Gp i).card:ℝ)) := by
      exact_mod_cast hcardN
    have H := div_le_div_of_nonneg_right hcard hpos.le
    rw [add_div,add_div] at H
    change 4*(((E i).card:ℝ)/scale i)≤max (20-4*(61/14)) (4*C-20)/2+ε at hE
    change 6*(((O i).card:ℝ)/scale i)≤max (20-6*U) (6*(11/3)-20)/2+ε at hO
    change ((Gp i).card:ℝ)/scale i≤(G-R')/2+ε at hGp
    rw [hcapE] at hE
    have hEB : ((E i).card:ℝ)/scale i≤(C-5)/2+ε := by linarith only [hE,hε]
    have hOB : ((O i).card:ℝ)/scale i≤1/6+ε := by linarith only [hO,hcapO,hε]
    have hGB : ((Gp i).card:ℝ)/scale i≤max 0 (2*A-5)/2+2*ε := by
      exact hGp.trans (by
        calc
          (G-R')/2+ε ≤ (max 0 (2*A-5)+2*ε)/2+ε :=
            add_le_add (div_le_div_of_nonneg_right hcapG (by norm_num : (0:ℝ)≤2)) (le_refl ε)
          _ = _ := by ring)
    have H2 := add_le_add hEB (add_le_add hOB hGB)
    refine H.trans (H2.trans_eq ?_)
    ring
  have hcutU : ∀ᶠ i in atTop, 0<cut U i := by
    filter_upwards [(hcut U hU0.le).eventually (lt_mem_nhds hU0)] with i hi
    by_contra! hz
    simp only [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hi
  have HT := tendsto_semigroup_closedWindow_of_prefixLimit p (cut U) (cut C)
    hcutU (monoCut (by dsimp only [U]; linarith)) (hcut U hU0.le) (hcut C (by norm_num [hC]))
  have H := le_of_tendsto HT hAll
  change w=F U at hw
  rw [←hw] at H
  change F C≤1
  by_cases hsign : 2*A-5≤0
  · rw [max_eq_left hsign] at H
    linarith only [H,hspan,hB',hlo,hC,he]
  · rw [max_eq_right (le_of_not_ge hsign)] at H
    linarith only [H,hspan,hB',hC,he]

end JSP000299
