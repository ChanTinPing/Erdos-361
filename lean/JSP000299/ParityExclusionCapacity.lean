import JSP000299.ParitySelectedWindows
import JSP000299.PrefixProfile
import Mathlib.Order.Filter.Finite

open Filter Topology
open scoped Classical
namespace JSP000299

/-- Turn an actual moving parity exclusion into all fixed strict interior
subwindows of a limiting band. Conservative limiting endpoints are allowed. -/
theorem eventually_parity_excluded_on_trim
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {u v : ℕ→ℕ}
    {a b lo hi : ℝ} {r : ℕ} (hs : Tendsto scale atTop atTop)
    (hu : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 a))
    (hv : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 b))
    (ha : a≤lo) (hb : hi≤b) (hl : 0≤lo) (h : lo<hi)
    (havoid : ∀ᶠ i in atTop, ∀ x : ℕ, u i≤x → x≤v i → x%2=r → x∉S i)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in atTop, ∀ x : ℕ, ⌊(lo+ε)*scale i⌋₊≤x → x≤⌊(hi-ε)*scale i⌋₊ →
      x%2=r → x∉S i := by
  let e := min ε ((hi-lo)/4)
  have he : 0<e := lt_min hε (by linarith only [h])
  have heε : e≤ε := min_le_left _ _
  have heL : 0≤lo+e := by linarith only [hl,he]
  have heR : 0≤hi-e := by linarith only [hl,h,min_le_right ε ((hi-lo)/4)]
  have hLe := tendsto_floor_mul_div scale hs (lo+e) heL
  have hRe := tendsto_floor_mul_div scale hs (hi-e) heR
  filter_upwards [hu.eventually_lt hLe (show a<lo+e by linarith only [ha,he]),
    hRe.eventually_lt hv (show hi-e<b by linarith only [hb,he]),havoid,
    hs.eventually (eventually_gt_atTop (0:ℝ))] with i hiu hiv hni hsi
  have hiu' : u i≤⌊(lo+e)*scale i⌋₊ := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hsi).1 hiu).le
  have hiv' : ⌊(hi-e)*scale i⌋₊≤v i := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hsi).1 hiv).le
  intro x hx hx' hr
  apply hni x _ _ hr
  · exact hiu'.trans ((Nat.floor_mono (mul_le_mul_of_nonneg_right
      (by linarith only [heε] : lo+e≤lo+ε) hsi.le)).trans hx)
  · exact hx'.trans ((Nat.floor_mono (mul_le_mul_of_nonneg_right
      (by linarith only [heε] : hi-ε≤hi-e) hsi.le)).trans hiv')

/-- Simultaneously remove the full capacity of finitely many forbidden
parity bands. Bands of different parities may overlap arbitrarily; for
each fixed parity, open bands must be disjoint. Actual exclusions on
every fixed strict interior window suffice, even when the limiting bands
share an endpoint. The scale is the same as that of the prefix profile. -/
theorem realized_parity_exclusion_capacity
    {ι : Type*} {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (I : Finset ι) (lo hi : ι → ℝ)
    (r : ι → ℕ) {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U)
    (hbox : ∀ j ∈ I, L ≤ lo j ∧ lo j < hi j ∧ hi j ≤ U ∧ r j < 2)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → r j = r k →
      hi j ≤ lo k ∨ hi k ≤ lo j)
    (hno : ∀ j ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ x : ℕ,
      ⌊(lo j + ε) * scale i⌋₊ ≤ x → x ≤ ⌊(hi j - ε) * scale i⌋₊ →
        x % 2 = r j → x ∉ S i) :
    (F U - F L) + (∑ j ∈ I, (hi j - lo j)) / 2 ≤ U - L := by
  classical
  by_contra! hb
  let W := ∑ j ∈ I, (hi j - lo j)
  let G := (F U-F L) + W/2 - (U-L)
  have hG : 0<G := by dsimp only [G,W]; linarith only [hb]
  have hW : 0≤W := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hbox j hj).2.1.le)
  have hD : 0<2*(W+1) := by positivity
  let δ := min (1/4) (G/(2*(W+1)))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hG hD)
  have hδ' : δ ≤ 1/4 := min_le_left _ _
  have hδW : δ*(2*(W+1)) ≤ G := (le_div_iff₀ hD).mp (min_le_right _ _)
  let ε (j : ι) := δ*(hi j-lo j)
  let a (j : ι) := lo j+ε j
  let b (j : ι) := hi j-ε j
  have hε (j) (hj : j∈I) : 0<ε j := mul_pos hδ (sub_pos.mpr (hbox j hj).2.1)
  have hab (j) (hj : j∈I) : a j<b j := by
    have h := mul_le_mul_of_nonneg_right hδ' (sub_nonneg.mpr (hbox j hj).2.1.le)
    dsimp only [a,b,ε]
    linarith only [h, (hbox j hj).2.1]
  have ha (j) (hj : j∈I) : L≤a j := by
    have H := (hbox j hj).1
    dsimp only [a]
    linarith only [H,hε j hj]
  have hbu (j) (hj : j∈I) : b j≤U := by
    have H := (hbox j hj).2.2.1
    dsimp only [b]
    linarith only [H,hε j hj]
  let A (i : ℕ) := ⌊L*scale i⌋₊
  let B (i : ℕ) := ⌊U*scale i⌋₊
  let u (i : ℕ) (j : ι) := ⌊a j*scale i⌋₊
  let v (i : ℕ) (j : ι) := ⌊b j*scale i⌋₊
  let P (i : ℕ) := closedPrefix (S i) (B i) \ closedPrefix (S i) (A i)
  let H (i : ℕ) (j : ι) : Finset ℕ :=
    (Finset.Ico (u i j/2+1) (v i j/2)).image (fun x => 2*x+r j)
  have hs := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hA := tendsto_floor_mul_div scale p.scaleTop L hL
  have hB := tendsto_floor_mul_div scale p.scaleTop U (hL.trans hLU)
  have hAB : ∀ᶠ i in atTop, A i≤B i := hs.mono (fun i hi =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right hLU hi.le))
  have hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 (F U-F L)) := by
    apply ((p.moving B U hB).sub (p.moving A L hA)).congr'
    filter_upwards [hAB] with i hi
    have hsub := closedPrefix_mono (S i) hi
    dsimp only [P]
    rw [←sub_div,←Nat.cast_sub (Finset.card_le_card hsub),←Finset.card_sdiff_of_subset hsub]
  have hwidth : Tendsto (fun i => ((B i-A i:ℕ):ℝ)/scale i) atTop (𝓝 (U-L)) := by
    apply (hB.sub hA).congr'
    filter_upwards [hAB] with i hi
    rw [Nat.cast_sub hi,sub_div]
  have hmass (j : ι) (hj : j∈I) :
      Tendsto (fun i => ((H i j).card:ℝ)/scale i) atTop (𝓝 ((b j-a j)/2)) := by
    have htU := tendsto_floor_mul_div scale p.scaleTop (a j) (hL.trans (ha j hj))
    have htV := tendsto_floor_mul_div scale p.scaleTop (b j) ((hL.trans (ha j hj)).trans (hab j hj).le)
    have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
    have htU' := (tendsto_half_nat_normalized htU p.scaleTop).add hinv
    have htV' := tendsto_half_nat_normalized htV p.scaleTop
    rw [add_zero] at htU'
    have ht := htV'.sub htU'
    rw [show b j/2-a j/2=(b j-a j)/2 by ring] at ht
    apply ht.congr'
    filter_upwards [htU'.eventually_lt htV' (show a j/2<b j/2 by linarith only [hab j hj]),hs]
        with i hlt hsi
    have hn : u i j/2+1≤v i j/2 := by
      have hr : ((u i j/2:ℕ):ℝ)+1 ≤ ((v i j/2:ℕ):ℝ) :=
        ((div_lt_div_iff_of_pos_right hsi).mp (by rw [add_div]; exact hlt)).le
      exact_mod_cast hr
    dsimp only [H]
    rw [Finset.card_image_of_injective _ (by intro x y he; change 2*x+r j=2*y+r j at he; omega),
      Nat.card_Ico, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one, sub_div, add_div]
  have hno' : ∀ᶠ i in atTop, ∀ j∈I, ∀ x : ℕ,
      u i j ≤ x → x ≤ v i j → x%2=r j → x∉S i :=
    (I.eventually_all).mpr (fun j hj => hno j hj (ε j) (hε j hj))
  have himem (i : ℕ) (j : ι) (hj : j∈I) (x : ℕ) (hx : x∈H i j) :
      u i j < x ∧ x < v i j ∧ x%2=r j := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu,hv⟩ := Finset.mem_Ico.mp hy
    have hr := (hbox j hj).2.2.2
    omega
  have hsum : Tendsto (fun i => ∑ j ∈ I, ((H i j).card:ℝ)/scale i) atTop
      (𝓝 (∑ j ∈ I, (b j-a j)/2)) :=
    tendsto_finsetSum I hmass
  have hcap : (F U-F L)+(∑ j ∈ I, (b j-a j)/2) ≤ U-L := by
    apply le_of_tendsto_of_tendsto (hP.add hsum) hwidth
    filter_upwards [hno',hs] with i hni hsi
    have hpairwise : (I : Set ι).PairwiseDisjoint (H i) := by
      intro j hj k hk hjk
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨hu,hv,hr⟩ := himem i j hj x hx
      obtain ⟨hu',hv',hr'⟩ := himem i k hk x hx'
      rcases hsep j hj k hk hjk (hr.symm.trans hr') with h|h
      · have hh : b j≤a k := by dsimp only [b,a]; linarith only [h,hε j hj,hε k hk]
        have hn : v i j≤u i k := Nat.floor_mono (mul_le_mul_of_nonneg_right hh hsi.le)
        omega
      · have hh : b k≤a j := by dsimp only [b,a]; linarith only [h,hε j hj,hε k hk]
        have hn : v i k≤u i j := Nat.floor_mono (mul_le_mul_of_nonneg_right hh hsi.le)
        omega
    have hpbox : ∀ x∈P i, x∈S i ∧ A i<x ∧ x≤B i := by
      intro x hx
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hx
      simp only [closedPrefix,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and] at hp hn
      exact ⟨hp.2,lt_of_not_ge (fun h => hn ⟨h,hp.2⟩),hp.1⟩
    have hd : Disjoint (P i) (I.biUnion (H i)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨hu,hv,hr⟩ := himem i j hj x hxj
      exact hni j hj x hu.le hv.le hr (hpbox x hx).1
    have hsub : P i ∪ I.biUnion (H i) ⊆ Finset.Ioc (A i) (B i) := by
      intro x hx
      apply Finset.mem_Ioc.mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (hpbox x hx).2
      · obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hu,hv,_⟩ := himem i j hj x hxj
        exact ⟨lt_of_le_of_lt (Nat.floor_mono (mul_le_mul_of_nonneg_right (ha j hj) hsi.le)) hu,
          hv.le.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right (hbu j hj) hsi.le))⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,Finset.card_biUnion hpairwise,Nat.card_Ioc] at hc
    have hr : ((P i).card:ℝ)+∑ j ∈ I, ((H i j).card:ℝ) ≤ ((B i-A i:ℕ):ℝ) := by
      exact_mod_cast hc
    have hr' := div_le_div_of_nonneg_right hr hsi.le
    simpa only [div_eq_mul_inv,add_mul,Finset.sum_mul] using hr'
  have hfactor : (∑ j ∈ I, (b j-a j)/2) = (1/2-δ)*W := by
    dsimp only [W]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by dsimp only [a,b,ε]; ring)
  rw [hfactor] at hcap
  rw [show (1/2-δ)*W=W/2-δ*W by ring] at hcap
  have hg : G≤δ*W := by dsimp only [G]; linarith only [hcap]
  have hδWnonneg : 0≤δ*W := mul_nonneg hδ.le hW
  have hsums : 2*(δ*W)+2*δ≤G := by
    rw [show 2*(δ*W)+2*δ=δ*(2*(W+1)) by ring]
    exact hδW
  linarith only [hδ,hg,hδWnonneg,hsums]

end JSP000299
