import JSP000299.SelectedSupport
import Mathlib.Topology.Order.Compact

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

private theorem eventually_selected_between
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) {s t : ℝ} (hs : 0≤s)
    (hst : s≤t) (hg : F s<F t) :
    ∀ᶠ i in atTop, ∃ b ∈ closedPrefix (S i) ⌊t*scale i⌋₊,
      s<(b:ℝ)/scale i ∧ (b:ℝ)/scale i≤t := by
  let L (i : ℕ) := ⌊s*scale i⌋₊
  let U (i : ℕ) := ⌊t*scale i⌋₊
  have ht := hs.trans hst
  have hL := p.moving L s (tendsto_floor_mul_div scale p.scaleTop s hs)
  have hU := p.moving U t (tendsto_floor_mul_div scale p.scaleTop t ht)
  filter_upwards [hL.eventually_lt hU hg,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hsi
  have H : (closedPrefix (S i) (L i)).card < (closedPrefix (S i) (U i)).card := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hsi).mp hi
  obtain ⟨b,hb,hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card H
  have hm := Finset.mem_filter.mp hb
  have hl : L i<b := by
    by_contra! h
    exact hbn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,h⟩,hm.2⟩)
  have hlo : s*scale i < (b:ℝ) := Nat.lt_of_floor_lt hl
  have hhi : (b:ℝ)≤t*scale i :=
    (by exact_mod_cast (Finset.mem_Icc.mp hm.1).2 : (b:ℝ)≤(U i:ℝ)).trans
      (Nat.floor_le (mul_nonneg ht hsi.le))
  exact ⟨b,hb,(lt_div_iff₀ hsi).2 hlo,(div_le_iff₀ hsi).2 hhi⟩

/-- Choose nearest actual integer prefix points at the two edges of a
positive-mass real profile interval. The two selected sequences are on
the same physical realization, not independent subsequences. -/
theorem exists_realized_profile_mass_edges
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hg : F u<F v) :
    ∃ (h H : ℝ) (x y : ℕ→ℕ),
      h∈Set.Icc u v ∧ H∈Set.Icc u v ∧ h≤H ∧ F h=F u ∧ F H=F v ∧
      (∀ᶠ i in atTop, x i∈S i) ∧ (∀ᶠ i in atTop, y i∈S i) ∧
      Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 h) ∧
      Tendsto (fun i => (y i:ℝ)/scale i) atTop (𝓝 H) := by
  let L := Set.Icc u v ∩ {t | F t=F u}
  let R := Set.Icc u v ∩ {t | F t=F v}
  have hLc : IsCompact L := isCompact_Icc.inter_right (isClosed_eq p.continuous continuous_const)
  have hRc : IsCompact R := isCompact_Icc.inter_right (isClosed_eq p.continuous continuous_const)
  obtain ⟨h,hh⟩ := hLc.exists_isGreatest ⟨u,⟨le_rfl,huv⟩,rfl⟩
  obtain ⟨H,hH⟩ := hRc.exists_isLeast ⟨v,⟨huv,le_rfl⟩,rfl⟩
  obtain ⟨hm,_,_⟩ := realized_standard_prefix_bounds p
  have hhI : h∈Set.Icc u v := hh.1.1
  have hHI : H∈Set.Icc u v := hH.1.1
  have hhF : F h=F u := hh.1.2
  have hHF : F H=F v := hH.1.2
  have hhv : h<v := by
    by_contra! he
    have he' : h=v := le_antisymm hhI.2 he
    linarith only [hhF,show F h=F v from congrArg F he',hg]
  have hHu : u<H := by
    by_contra! he
    have he' : H=u := le_antisymm he hHI.1
    linarith only [hHF,show F H=F u from congrArg F he',hg]
  have hhH : h≤H := by
    by_contra! he
    have he' := hm he.le
    linarith only [he',hhF,hHF,hg]
  let Q (i : ℕ) := closedPrefix (S i) ⌊v*scale i⌋₊
  have hQ (i : ℕ) : (Q i).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,(S i).zero_mem⟩⟩
  have hnearest (r : ℝ)
      (hnear : ∀ e : ℝ, 0<e → ∀ᶠ i in atTop,
        ∃ b∈Q i, |(b:ℝ)/scale i-r|<e) :
      ∃ x : ℕ→ℕ, (∀ᶠ i in atTop, x i∈S i) ∧
        Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 r) := by
    have hex (i : ℕ) := Finset.exists_min_image (Q i) (fun b => |(b:ℝ)/scale i-r|) (hQ i)
    choose x hx hxbest using hex
    refine ⟨x,Eventually.of_forall (fun i => (Finset.mem_filter.mp (hx i)).2),?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnear ε hε] with i hi
    obtain ⟨b,hb,hb'⟩ := hi
    rw [Real.dist_eq]
    exact (hxbest i b hb).trans_lt hb'
  have hnearL (e : ℝ) (he : 0<e) : ∀ᶠ i in atTop, ∃ b∈Q i, |(b:ℝ)/scale i-h|<e := by
    let t := min v (h+e/2)
    have hht : h<t := lt_min hhv (by linarith)
    have htv : t≤v := min_le_left _ _
    have hF : F h<F t := by
      by_contra! Hle
      have Hmem : t∈L := ⟨⟨hhI.1.trans hht.le,htv⟩,
        le_antisymm (Hle.trans_eq hhF) (hhF.symm.le.trans (hm hht.le))⟩
      exact (not_lt_of_ge (hh.2 Hmem)) hht
    filter_upwards [eventually_selected_between p (hu.trans hhI.1) hht.le hF,
      p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hsi
    obtain ⟨b,hb,hl,hr⟩ := hi
    have hb' := Finset.mem_filter.mp hb
    have hQ' : b∈Q i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.zero_le _,(Finset.mem_Icc.mp hb'.1).2.trans
        (Nat.floor_mono (mul_le_mul_of_nonneg_right htv hsi.le))⟩,hb'.2⟩
    have hte : t≤h+e/2 := min_le_right _ _
    exact ⟨b,hQ',abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  have hnearR (e : ℝ) (he : 0<e) : ∀ᶠ i in atTop, ∃ b∈Q i, |(b:ℝ)/scale i-H|<e := by
    let t := max u (H-e/2)
    have hlt : t<H := max_lt hHu (by linarith)
    have hut : u≤t := le_max_left _ _
    have hF : F t<F H := by
      by_contra! Hle
      have Hmem : t∈R := ⟨⟨hut,hlt.le.trans hHI.2⟩,
        le_antisymm ((hm hlt.le).trans_eq hHF) (hHF.symm.le.trans Hle)⟩
      exact (not_lt_of_ge (hH.2 Hmem)) hlt
    filter_upwards [eventually_selected_between p (hu.trans hut) hlt.le hF,
      p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hsi
    obtain ⟨b,hb,hl,hr⟩ := hi
    have hb' := Finset.mem_filter.mp hb
    have hQ' : b∈Q i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.zero_le _,(Finset.mem_Icc.mp hb'.1).2.trans
        (Nat.floor_mono (mul_le_mul_of_nonneg_right hHI.2 hsi.le))⟩,hb'.2⟩
    have hte : H-e/2≤t := le_max_right _ _
    exact ⟨b,hQ',abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨x,hx,hxlim⟩ := hnearest h hnearL
  obtain ⟨y,hy,hylim⟩ := hnearest H hnearR
  exact ⟨h,H,x,y,hhI,hHI,hhH,hhF,hHF,hx,hy,hxlim,hylim⟩

end JSP000299
