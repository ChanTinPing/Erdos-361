import JSP000299.ThirdCrossingPhaseLimit
import JSP000299.ThirdCrossingOneLayer
import JSP000299.ThirdCrossingLargeIndex
import JSP000299.ThirdCrossingCoarseClose
import Mathlib.Order.Filter.Finite

open Filter Topology
open scoped Pointwise Classical
namespace JSP000299.ThirdCrossing
open Certificates

private theorem scaled_mul_nat {r : ℕ→ℝ} {n : ℕ→ℕ} {N : ℝ}
    (h : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N)) (k : ℕ) :
    Tendsto (fun i => ((k*n i:ℕ):ℝ)/r i) atTop (𝓝 ((k:ℝ)*N)) := by
  simpa only [Nat.cast_mul,mul_div_assoc] using h.const_mul (k:ℝ)

private theorem scaled_add_nat {r : ℕ→ℝ} {a b : ℕ→ℕ} {A B : ℝ}
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B)) :
    Tendsto (fun i => ((a i+b i:ℕ):ℝ)/r i) atTop (𝓝 (A+B)) := by
  simpa only [Nat.cast_add,add_div] using ha.add hb

private theorem eventually_lt_nat_scale {r : ℕ→ℝ} {a b : ℕ→ℕ} {A B : ℝ}
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B)) (h : A<B) :
    ∀ᶠ i in atTop, a i<b i := by
  filter_upwards [ha.eventually_lt hb h,hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi hs
  exact_mod_cast (div_lt_div_iff_of_pos_right hs).mp hi

/-- Close the remaining one-layer case entirely from genuine integer
arcs, compact profile mass, and the reduced quotient certificate. -/
theorem oneLayer_quotient_close : OneLayerQuotientObligation := by
  intro S P scale F p n a b A B w hn hdeep hN hA hB hmass hsrc hfull hbad h3 h4 h5 hD2 hcap
  let N := targetR
  let C := capR
  let D := B-A
  let R := N-5*A
  let X := R-D
  let Y := R+A-2*D
  have hT : N=55/3 := rfl
  have hC : C=67/12 := rfl
  have hD2' : 2*w≤D := hD2
  have h5' : N≤5*A+4*D-6*w := h5
  have hB' : A+D≤C := by dsimp only [D,C]; linarith only [hcap]
  have hA3 : 3<A := by linarith only [h3,hbad]
  have hD0 : 0<D := by linarith only [hD2',hbad]
  have hD31 : D≤31/12 := by linarith only [hB',hC,hA3]
  have hDR : D<R := by dsimp only [R]; linarith only [hB',h4,hbad,hT,hC]
  have hR2 : R<2*D := by dsimp only [R]; linarith only [h5',hD31,hbad]
  have hA2 : 2*D<R+A := by dsimp only [R]; linarith only [hB',h4,hbad,hT,hC]
  have hA3' : R+A<3*D := by dsimp only [R]; linarith only [h5',hbad,hT,hA3]
  have hXY : X<Y := by dsimp only [X,Y]; linarith only [hA3,hD31]
  let d (i : ℕ) := b i-a i
  let r (i : ℕ) := n i-5*a i
  let s (i : ℕ) := r i-d i
  let t (i : ℕ) := r i+a i-2*d i
  let lo (i : ℕ) := a i+s i
  let hi (i : ℕ) := a i+t i
  let W (i : ℕ) := (P i).image (fun x : ℕ => x-a i)
  let M (i : ℕ) := (W i).filter (fun x => s i≤x∧x≤t i)
  let Bz (i : ℕ) := spanResidues (W i) (d i)
  let K (i : ℕ) := Nat.card (SpanQuotient (Bz i))
  let V (i : ℕ) := (projectedSpan (Bz i)).card
  let h (i : ℕ) := ((Bz i)+(Bz i)).addStab.card
  let m := F (A+Y)-F (A+X)
  have hr := p.scaleTop
  have hspos := hr.eventually (eventually_gt_atTop (0:ℝ))
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hr
  have hDlim : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D) :=
    (tendsto_nat_sub_of_strict hr hB hA (by dsimp only [D] at hD0; linarith only [hD0])).1
  have hRpair := tendsto_nat_sub_of_strict hr hN (scaled_mul_nat hA 5)
    (by norm_num; dsimp only [R] at hDR; linarith only [hDR,hD0])
  have hRlim : Tendsto (fun i => (r i:ℝ)/scale i) atTop (𝓝 R) := by
    simpa only [Nat.cast_ofNat] using hRpair.1
  have hN5 : ∀ᶠ i in atTop, n i=5*a i+r i := hRpair.2.mono (fun i hi => by
    change 5*a i≤n i at hi
    exact (Nat.add_sub_of_le hi).symm)
  have hSlim : Tendsto (fun i => (s i:ℝ)/scale i) atTop (𝓝 X) :=
    (tendsto_nat_sub_of_strict hr hRlim hDlim hDR).1
  have hTlim : Tendsto (fun i => (t i:ℝ)/scale i) atTop (𝓝 Y) := by
    have H := tendsto_nat_sub_of_strict hr (scaled_add_nat hRlim hA) (scaled_mul_nat hDlim 2)
      (by norm_num; exact hA2)
    simpa only [Nat.cast_ofNat] using H.1
  have hWidthlim : Tendsto (fun i => ((t i-s i:ℕ):ℝ)/scale i) atTop (𝓝 (A-D)) := by
    have H := (tendsto_nat_sub_of_strict hr hTlim hSlim hXY).1
    have he : Y-X=A-D := by dsimp only [Y,X]; ring
    rwa [he] at H
  have hLo := scaled_add_nat hA hSlim
  have hHi := scaled_add_nat hA hTlim
  have hposA : ∀ᶠ i in atTop, 0<a i := by
    filter_upwards [hA.eventually (lt_mem_nhds (by linarith only [hA3] : 0<A)),hspos] with i hi hp
    change 0<(a i:ℝ)/scale i at hi
    have H := (lt_div_iff₀ hp).mp hi
    exact_mod_cast (by linarith only [H] : 0<(a i:ℝ))
  have hloNat : ∀ᶠ i in atTop, 0<lo i := hposA.mono (fun i h => by dsimp only [lo]; omega)
  have hstNat := eventually_lt_nat_scale hr hSlim hTlim hXY
  have hleNat : ∀ᶠ i in atTop, lo i≤hi i := hstNat.mono (fun _ h => Nat.add_le_add_left h.le _)
  have htNat := eventually_lt_nat_scale hr hTlim hDlim (by dsimp only [Y]; linarith only [hA3'])
  have hMidT := tendsto_semigroup_closedWindow_of_prefixLimit p lo hi hloNat hleNat hLo hHi
  have hMt : Tendsto (fun i => ((M i).card:ℝ)/scale i) atTop (𝓝 m) := by
    apply hMidT.congr'
    filter_upwards [hsrc,hfull,hstNat,htNat] with i hs hw hst ht
    have he := shifted_middle_card_eq hs.bounds hs.included hw hs.increasing.le hst.le
      (show t i≤b i-a i from ht.le)
    exact congrArg (fun x : ℕ => (x:ℝ)/scale i) he.symm
  have hOpEnd (k j : ℕ) (hk : 2≤k) (hkj : k+j=5) :
      m≤max (R/(k:ℝ)-X) (Y-R/(k:ℝ)) := by
    have haJ : ∀ᶠ i in atTop, j*a i∈S i := hsrc.mono (fun i hi => by
      simpa only [Nat.nsmul_eq_mul] using (S i).nsmul_mem (hi.included _ hi.min_mem) j)
    have H := repeated_profile_endpoint_bound p lo hi n (fun i => j*a i) k hk
      hloNat hleNat hn haJ hLo hHi hN (scaled_mul_nat hA j)
    have hkR : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have hkjr : (k:ℝ)+(j:ℝ)=5 := by exact_mod_cast hkj
    have hcancel : (k:ℝ)*(R/(k:ℝ))=R := by rw [mul_comm,div_mul_cancel₀ _ hkR.ne']
    have hr1 : N-(j:ℝ)*A-(k:ℝ)*(A+X)=(k:ℝ)*(R/(k:ℝ)-X) := by
      rw [mul_sub,hcancel]
      dsimp only [R,N]
      linear_combination -A*hkjr
    have hr2 : (k:ℝ)*(A+Y)-(N-(j:ℝ)*A)=(k:ℝ)*(Y-R/(k:ℝ)) := by
      rw [mul_sub,hcancel]
      dsimp only [R,N]
      linear_combination A*hkjr
    change (k:ℝ)*m≤ max (N-(j:ℝ)*A-(k:ℝ)*(A+X)) ((k:ℝ)*(A+Y)-(N-(j:ℝ)*A)) at H
    rw [hr1,hr2] at H
    rcases le_total (R/(k:ℝ)-X) (Y-R/(k:ℝ)) with z|z
    · rw [max_eq_right z,max_eq_right (mul_le_mul_of_nonneg_left z hkR.le)] at *
      exact (mul_le_mul_iff_of_pos_left hkR).mp H
    · rw [max_eq_left z,max_eq_left (mul_le_mul_of_nonneg_left z hkR.le)] at *
      exact (mul_le_mul_iff_of_pos_left hkR).mp H
  have hEnd3 := hOpEnd 3 2 (by decide) (by decide)
  have hEnd4 := hOpEnd 4 1 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at hEnd3 hEnd4
  have hIntDR := eventually_lt_nat_scale hr hDlim hRlim hDR
  have hIntR2 := eventually_lt_nat_scale hr hRlim (scaled_mul_nat hDlim 2) (by norm_num; exact hR2)
  have hIntA2 := eventually_lt_nat_scale hr (scaled_mul_nat hDlim 2) (scaled_add_nat hRlim hA)
    (by norm_num; exact hA2)
  have hIntA3 := eventually_lt_nat_scale hr (scaled_add_nat hRlim hA) (scaled_mul_nat hDlim 3)
    (by norm_num; exact hA3')
  have hArc : ∀ᶠ i in atTop, 0<d i ∧ n i=5*a i+r i ∧
      (0:ZMod (d i))∈Bz i ∧ (r i:ZMod (d i))∉(Bz i)+(Bz i) ∧
      ((r i+a i:ℕ):ZMod (d i))∉(Bz i)+(Bz i) ∧
      (∀ x∈W i, 0<x → x<s i → ((s i-x:ℕ):ZMod (d i))∉(Bz i)+(Bz i)) ∧
      (∀ x∈W i, t i<x → x<d i → ((d i+t i-x:ℕ):ZMod (d i))∉(Bz i)+(Bz i)) ∧
      3*(P i).card≤d i+(M i).card+h i+4 := by
    filter_upwards [hsrc,hn,hN5,hIntDR,hIntR2,hIntA2,hIntA3,hstNat] with i hs hni h5i hdi hri hai hhi hst
    have hd0 : 0<d i := Nat.sub_pos_of_lt hs.increasing
    obtain ⟨hc,hQ,h0,ham,hbm,hmem⟩ := canonical_shifted_section hs
    have H := oneLayer_finite_arc_geometry (S i) (W i) hni ham hbm hQ hmem h0 h5i hd0 hdi hri hai hhi hst.le
    change (r i:ZMod (d i))∉(Bz i)+(Bz i) ∧
      ((r i+a i:ℕ):ZMod (d i))∉(Bz i)+(Bz i) ∧
      (∀ x∈W i, 0<x → x<s i → ((s i-x:ℕ):ZMod (d i))∉(Bz i)+(Bz i)) ∧
      (∀ x∈W i, t i<x → x<d i → ((d i+t i-x:ℕ):ZMod (d i))∉(Bz i)+(Bz i)) ∧
      3*(W i).card≤d i+(M i).card+h i+4 at H
    have hz : (0:ZMod (d i))∈Bz i := Finset.mem_image.mpr ⟨0,h0,by simp⟩
    change (W i).card=(P i).card at hc
    exact ⟨hd0,h5i,hz,H.1,H.2.1,H.2.2.1,H.2.2.2.1,by simpa only [hc] using H.2.2.2.2⟩
  have hGe : ∀ᶠ i in atTop, 0<K i ∧ 2*V i≤K i ∧
      (P i).card≤V i*(d i/K i+1) ∧
      (M i).card≤V i*((t i-s i)/K i+1) ∧
      (P i).card≤(K i+1-2*V i)*(d i/K i+1)+(M i).card+2 := by
    filter_upwards [hArc,hsrc,hstNat,htNat] with i ar hs hst ht
    letI : NeZero (d i) := ⟨ar.1.ne'⟩
    obtain ⟨hc,hQ,h0,_,_,_⟩ := canonical_shifted_section hs
    have E := finite_quotient_capacities (W i) ar.1 hst.le ht hQ h0 ar.2.2.2.1 ar.2.2.2.2.2.1 ar.2.2.2.2.2.2.1
    change 0<K i ∧ 2*V i≤K i ∧
      (W i).card≤V i*(d i/K i+1) ∧
      (M i).card≤V i*((t i-s i)/K i+1) ∧
      (W i).card≤(K i+1-2*V i)*(d i/K i+1)+(M i).card+2 at E
    change (W i).card=(P i).card at hc
    rwa [hc] at E
  -- Large and bounded quotient indices are assembled separately below.
  have hSmall : ∀ᶠ i in atTop, K i≤34 := by
    by_contra! H
    have hBig : ∃ᶠ i in atTop, 35≤K i := (not_eventually.mp H).mono (fun _ hx => by omega)
    have hTgt := ((hDlim.add hMt).add (hDlim.div_const (35:ℝ))).add (hinv.const_mul (4:ℝ))
    simp only [mul_zero,add_zero] at hTgt
    have Hout : 3*w≤D+m+D/35 := by
      apply le_of_tendsto_of_tendsto_of_frequently (hmass.const_mul (3:ℝ)) hTgt
      apply ((hBig.and_eventually hArc).and_eventually hspos).mono
      rintro i ⟨⟨hK,har⟩,hp⟩
      letI : NeZero (d i) := ⟨har.1.ne'⟩
      have Hs : (K i)*(h i)=d i := spanQuotient_card_mul_stab (Bz i) har.2.2.1
      have hH : 35*h i≤d i := (Nat.mul_le_mul_right (h i) hK).trans_eq Hs
      have hHR : (h i:ℝ)≤(d i:ℝ)/35 := (le_div_iff₀ (by norm_num : (0:ℝ)<35)).2 (by
        have hh : (35:ℝ)*(h i:ℝ)≤(d i:ℝ) := by exact_mod_cast hH
        linarith only [hh])
      have Hn : 3*((P i).card:ℝ)≤(d i:ℝ)+((M i).card:ℝ)+(h i:ℝ)+4 := by exact_mod_cast har.2.2.2.2.2.2.2
      have Hn' : 3*((P i).card:ℝ)≤(d i:ℝ)+((M i).card:ℝ)+(d i:ℝ)/35+4 := by linarith only [Hn,hHR]
      have HH := div_le_div_of_nonneg_right Hn' hp.le
      have hSwap : ((d i:ℝ)/35)/scale i=((d i:ℝ)/scale i)/35 := by ring
      simpa only [add_div,mul_div_assoc,hSwap,mul_one_div] using HH
    exact no_outer_lift_large_index (d:=35) hbad h3 h4 h5' hD2' hB' (by decide) hEnd3 hEnd4 Hout
  have hPair : ∃ (q : ℕ×ℕ), (∃ᶠ i in atTop, (K i,V i)=q) ∧ 1≤q.1 ∧ q.1≤34 := by
    let L := (Finset.Icc 1 34 : Finset ℕ).product (Finset.Icc 0 34)
    have HE : ∀ᶠ i in atTop, ∃ q∈L, (K i,V i)=q := by
      filter_upwards [hSmall,hGe] with i hk hgi
      refine ⟨(K i,V i),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hgi.1,hk⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩⟩,rfl⟩
    obtain ⟨q,hL,hq⟩ := (Finset.frequently_exists L).mp HE.frequently
    have HH := Finset.mem_Icc.mp ((Finset.mem_product.mp hL).1)
    exact ⟨q,hq,HH.1,HH.2⟩
  obtain ⟨⟨k,v⟩,hFreq,hk0,hk34⟩ := hPair
  have hkpos : 0<k := hk0
  have hkv : 2*v≤k := by
    obtain ⟨i,hev,he⟩ := (hFreq.and_eventually hGe).exists
    have h1 := congrArg Prod.fst hev
    have h2 := congrArg Prod.snd hev
    change K i=k at h1
    change V i=v at h2
    have H := he.2.1
    rwa [h1,h2] at H
  have hGood : 3≤k ∧ k≠5 := by
    obtain ⟨i,⟨e,ar⟩,hd⟩ := ((hFreq.and_eventually hArc).and_eventually (hdeep k hkpos)).exists
    letI : NeZero (d i) := ⟨ar.1.ne'⟩
    have hKi : K i=k := congrArg Prod.fst e
    have hDiv : Nat.card (SpanQuotient (Bz i))∣n i := by change K i∣n i; rwa [hKi]
    have H := span_order_ne_of_omissions (Bz i) ar.2.2.1 ar.2.1 hDiv ar.2.2.2.1 ar.2.2.2.2.1
    change 3≤K i ∧ K i≠5 at H
    rwa [hKi] at H
  have small (e : ℕ) {U : ℝ} {s : ℕ→ℕ}
      (ht : Tendsto (fun i => (s i:ℝ)/scale i) atTop (𝓝 U)) :
      Tendsto (fun i => (e:ℝ)*((s i:ℝ)/scale i/(k:ℝ)+1/scale i)) atTop (𝓝 ((e:ℝ)/(k:ℝ)*U)) := by
    have H := ((ht.div_const (k:ℝ)).add hinv).const_mul (e:ℝ)
    simp only [add_zero] at H
    convert H using 2 <;> ring
  have hull : w≤(v:ℝ)/(k:ℝ)*D := by
    apply le_of_tendsto_of_tendsto_of_frequently hmass (small v hDlim)
    apply ((hFreq.and_eventually hGe).and_eventually hspos).mono
    rintro i ⟨⟨e,ge⟩,hs⟩
    have hK : K i=k := congrArg Prod.fst e
    have hV : V i=v := congrArg Prod.snd e
    have H := ge.2.2.1
    rw [hK,hV] at H
    exact normalized_block_budget ((P i).card) v (d i) k (scale i) hs hkpos H
  have hmCap : m≤(v:ℝ)/(k:ℝ)*(A-D) := by
    apply le_of_tendsto_of_tendsto_of_frequently hMt (small v hWidthlim)
    apply ((hFreq.and_eventually hGe).and_eventually hspos).mono
    rintro i ⟨⟨e,ge⟩,hs⟩
    have hK : K i=k := congrArg Prod.fst e
    have hV : V i=v := congrArg Prod.snd e
    have H := ge.2.2.2.1
    rw [hK,hV] at H
    exact normalized_block_budget ((M i).card) v (t i-s i) k (scale i) hs hkpos H
  let e := k+1-2*v
  have hExtR : w≤(e:ℝ)/(k:ℝ)*D+m := by
    have ht := ((small e hDlim).add hMt).add (hinv.const_mul (2:ℝ))
    simp only [mul_zero,add_zero] at ht
    apply le_of_tendsto_of_tendsto_of_frequently hmass ht
    apply ((hFreq.and_eventually hGe).and_eventually hspos).mono
    rintro i ⟨⟨ee,ge⟩,hp⟩
    have hK : K i=k := congrArg Prod.fst ee
    have hV : V i=v := congrArg Prod.snd ee
    have H := ge.2.2.2.2
    rw [hK,hV] at H
    change (P i).card≤e*(d i/k+1)+(M i).card+2 at H
    have HR : ((P i).card:ℝ)≤((e*(d i/k+1):ℕ):ℝ)+((M i).card:ℝ)+2 := by exact_mod_cast H
    have HM := div_le_div_of_nonneg_right HR hp.le
    rw [add_div,add_div] at HM
    have HB := normalized_block_budget (e*(d i/k+1)) e (d i) k (scale i) hp hkpos le_rfl
    have HH := HM.trans (add_le_add (add_le_add HB (le_refl _)) (le_refl _))
    simpa only [mul_one_div] using HH
  have heR : (e:ℝ)/(k:ℝ)=1-(2*(v:ℝ)-1)/(k:ℝ) := by
    have hkR : (k:ℝ)≠0 := by exact_mod_cast hkpos.ne'
    dsimp only [e]
    rw [Nat.cast_sub (by omega : 2*v≤k+1)]
    push_cast
    field_simp <;> ring
  rw [heR] at hExtR
  have hkl : 12*k≤31*v := by
    have hg := mul_le_mul_of_nonneg_left hD31
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _): 0≤(v:ℝ)/(k:ℝ))
    have hG := hbad.trans_le (hull.trans hg)
    have hkr : 0<(k:ℝ) := by exact_mod_cast hkpos
    have hp : (12:ℝ)*(k:ℝ)≤31*(v:ℝ) := by
      have HH : (1:ℝ)<((v:ℝ)* (31/12))/(k:ℝ) := by
        rw [mul_div_right_comm]
        exact hG
      have H := (lt_div_iff₀ hkr).mp HH
      linarith only [H]
    exact_mod_cast hp
  exact no_outer_lift_small_index hGood.1 hk34 hGood.2 hkl hkv hbad h3 h4 h5' hD2' hB'
    hull hmCap hEnd3 hEnd4 hExtR

end JSP000299.ThirdCrossing
