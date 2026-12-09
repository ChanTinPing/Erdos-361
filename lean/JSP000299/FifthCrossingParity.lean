import JSP000299.LevProfileExtract
import JSP000299.RepeatedEvenEndpoint
import JSP000299.SmallCrossingFiveProfile

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

private theorem le_by_fifth_even_band {A B w : ℝ} (hA : 3≤A) (hB : B≤fifthGap A)
    (hw : (4-A)/3<w) (hspan : 2*w≤B-A) :
    7*A+(2*(B-A)-4*w)<23 ∧ 25<7*B-(2*(B-A)-4*w) := by
  unfold fifthGap at hB
  constructor <;> linarith only [hA,hB,hw,hspan]

private theorem le_by_fifth_g1 {A B w : ℝ} {κ : ℕ} (hA : 3≤A) (hA' : A≤34/11)
    (hB : B≤fifthGap A) (hw : (4-A)/3<w) (hspan : w≤B-A) (hκ : κ=1 ∨ κ=2) :
    let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*w)
    9*A+D<30 ∧ 30<9*B-D := by
  have hL : B-A≤3/4 := by unfold fifthGap at hB; linarith
  rcases hκ with h|h <;> subst κ <;> norm_num <;>
    constructor <;> linarith only [hA,hA',hL,hw,hspan]

private theorem le_by_fifth_g2 {A B w : ℝ} (hA : 3≤A) (hA' : A≤34/11)
    (hB : B≤fifthGap A) (hw : (4-A)/3<w) (hspan : 2*w≤B-A) :
    9*A+(2*(B-A)-4*w)<30 ∧ 30<9*B-(2*(B-A)-4*w) := by
  have hL : B-A≤3/4 := by unfold fifthGap at hB; linarith
  constructor <;> linarith only [hA,hA',hL,hw,hspan]

private theorem fifth_lev_type {A B w : ℝ} {g κ : ℕ} (hA : 3≤A) (hA' : A≤34/11)
    (hB : B≤fifthGap A) (hw : (4-A)/3<w)
    (hg : 0<g) (hk : 0<κ) (hspan : (g:ℝ)*(κ:ℝ)*w≤B-A) :
    (g=1 ∧ (κ=1 ∨ κ=2)) ∨ (g=2 ∧ κ=1) := by
  have hL : B-A≤3/4 := by unfold fifthGap at hB; linarith
  have hw0 : 0<w := by linarith
  have hlim : g*κ≤2 := by
    by_contra! hb
    have hc : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hb
    have hs := mul_le_mul_of_nonneg_right hc hw0.le
    linarith only [hs,hspan,hL,hw,hA']
  rcases (show g=1 ∨ g=2 ∨ 3≤g by omega) with h|h|h
  · subst g
    simp only [one_mul] at hlim
    exact Or.inl ⟨rfl,by omega⟩
  · subst g
    exact Or.inr ⟨rfl,by omega⟩
  · have hh := Nat.mul_le_mul_left g (show 1≤κ by omega)
    rw [Nat.mul_one] at hh
    omega

/-- In the mixed-parity last branch, every eventually selected physical
point in the upper window is even. The entire real window fits strictly
inside the band of seven early summands, so this is an eventual
simultaneous assertion, not an assumption on a particular chosen shift. -/
theorem fifth_mixedParity_eventually_upper_even
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {P : ℕ→Finset ℕ}
    (a b n u v : ℕ→ℕ) {A B w : ℝ}
    (hscale : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 (30:ℝ)))
    (hU : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 (5:ℝ)))
    (hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 (7:ℝ)))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 2 1)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hne : ∀ᶠ i in atTop, 2∣n i)
    (hao : ∀ᶠ i in atTop, ¬2∣a i)
    (hl : 7*A+(2*(B-A)-4*w)<23)
    (hr : 25<7*B-(2*(B-A)-4*w)) :
    ∀ᶠ i in atTop, ∀ x, u i≤x → x≤v i → x∈S i → 2∣x := by
  let D : ℝ := 2*(B-A)-4*w
  let d (i : ℕ) : ℝ := 2*(levLeftOffset (P i) (a i) (b i):ℝ)
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
  have hD : Tendsto (fun i => d i/scale i) atTop (𝓝 D) := by
    have H := (((hB.sub hA).const_mul (2:ℝ)).sub (hP.const_mul 4)).add (hinv.const_mul 4)
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [hsrc] with i hi
    have hκ : ((b i-a i)/2-1)/((P i).card-2)=1 := by
      simpa only [levKappa,hi.step] using hi.antiDensity
    have He := lev_physical_offset_eq (P i) hi.increasing.le hi.max_mem hi.step hκ
    have HC := congrArg (fun z : ℤ => (z:ℝ)) He
    push_cast at HC
    norm_num at HC
    have hcard : 2≤(P i).card := by have HH := hi.three; omega
    rw [Nat.cast_sub hcard,Nat.cast_ofNat] at HC
    change _=d i/scale i
    dsimp [d]
    rw [HC]
    ring
  have hleft := (((hA.const_mul (7:ℝ)).add hD).add hV).eventually_lt hN (by dsimp [D] at *; linarith)
  have hright := hN.eventually_lt (((hB.const_mul (7:ℝ)).sub hD).add hU) (by dsimp [D] at *; linarith)
  have hpos := hscale.eventually (eventually_gt_atTop (0:ℝ))
  have hv_le := hV.eventually_lt hN (by norm_num)
  filter_upwards [hsrc,hn,hne,hao,hleft,hright,hpos,hv_le] with i hi hni hei hoi hli hri hsi hv
  intro x hx hy hs
  by_contra! hxodd
  have hliR : (v i:ℝ)+7*(a i:ℝ)+d i < (n i:ℝ) := by
    apply (div_lt_div_iff_of_pos_right hsi).mp
    simp only [add_div,mul_div_assoc]
    linarith only [hli]
  have hriR : (n i:ℝ) < (u i:ℝ)+7*(b i:ℝ)-d i := by
    apply (div_lt_div_iff_of_pos_right hsi).mp
    simp only [sub_div,add_div,mul_div_assoc]
    linarith only [hri]
  have hxR : (x:ℝ)≤(v i:ℝ) := by exact_mod_cast hy
  have hxR' : (u i:ℝ)≤(x:ℝ) := by exact_mod_cast hx
  have hL : (x:ℤ)+7*(a i:ℤ)+2*levLeftOffset (P i) (a i) (b i) ≤ (n i:ℤ) := by
    have H : (x:ℝ)+7*(a i:ℝ)+d i ≤ (n i:ℝ) := by linarith only [hliR,hxR]
    change (x:ℝ)+7*(a i:ℝ)+2*(levLeftOffset (P i) (a i) (b i):ℝ) ≤ (n i:ℝ) at H
    exact_mod_cast H
  have hR : (n i:ℤ) ≤ (x:ℤ)+7*(b i:ℤ)-2*levLeftOffset (P i) (a i) (b i) := by
    have H : (n i:ℝ) ≤ (x:ℝ)+7*(b i:ℝ)-d i := by linarith only [hriR,hxR']
    change (n i:ℝ) ≤ (x:ℝ)+7*(b i:ℝ)-2*(levLeftOffset (P i) (a i) (b i):ℝ) at H
    exact_mod_cast H
  have hxle : x≤n i := hy.trans (by exact_mod_cast
    ((div_lt_div_iff_of_pos_right hsi).mp hv).le)
  have hCong : (2:ℤ)∣(n i:ℤ)-(x:ℤ)-(7:ℤ)*a i := by omega
  apply hni
  refine lev_physical_band_forces_semigroup_mem (S i) (P i) (h:=7) hi.bounds hi.min_mem hi.max_mem
    hi.increasing hi.included hi.three hs hxle ?_ ?_ ?_
  · rw [hi.step]
    have H : ((b i-a i)/2-1)/((P i).card-2)=1 := by
      simpa only [levKappa,hi.step] using hi.antiDensity
    rw [H]
    decide
  · simpa only [hi.step,Nat.cast_ofNat] using hCong
  · rw [hi.step]
    exact Finset.mem_Icc.mpr ⟨hL,hR⟩

/-- Actual semigroup proof of the narrow two-layer exception at c=7/30.
The canonical step and anti-density stay attached to the finite source;
the case of odd minimum with step 2 restricts the real upper window to
even integers via true seven-fold Lev filling. -/
theorem smallCrossing5_twoLayers_physical
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (ha : ∀ᶠ k in atTop, 0<a k ∧ a k∈S k ∧ ∀ x∈S k, 0<x→a k≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ)))
    (hz : ∀ t≤A, F t=0) (hA₀ : 3<A) (hA₁ : A<34/11)
    (hbad : 1<F 7) : False := by
  let D := fifthGap A
  let w := F D
  have hDeq : D=(30-5*A)/4 := rfl
  obtain ⟨hm,_,hunit⟩ := realized_standard_prefix_bounds p
  have Hgap (t : ℝ) (ht₁ : D≤t) (ht₂ : t≤5) : F t=F D :=
    smallCrossing_adjustableGap p n 5 A (by decide) hn hd (by norm_num; exact hN)
      hz hm hunit (by norm_num; exact hbad) (by linarith) (by norm_num; linarith)
      ht₁ (by norm_num; exact ht₂)
  have hf := Hgap (7-A) (by linarith) (by linarith)
  have h5 := Hgap 5 (by linarith) (by norm_num)
  have htrue := certificate_trueAperyModulus_of_prefixLimit p n a (show 0<A by linarith) hn hd
    (ha.mono (fun _ H => H.2.1)) hN hA
  have hrow := (smallCrossing5_twoLayers_rows F A htrue hz hf (by linarith) (by linarith)).1
    (by linarith)
  have hw : (4-A)/3<w := by change F 7≤A/4+3*w/4 at hrow; linarith
  have hw0 : 0<w := by linarith
  have hF : F A<F D := by rw [hz A le_rfl]; exact hw0
  obtain ⟨φ,b,B,g,κ,hφ,hBD,hg,hκ,hspan,hB,hs⟩ :=
    exists_realized_lev_profile_section p a ha hA (by linarith) (by linarith) hF
  have hφ' := hφ.tendsto_atTop
  let S' := S ∘ φ
  let r := scale ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let v (i : ℕ) := ⌊D*r i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  change (g:ℝ)*(κ:ℝ)*(F D-F A)≤B-A at hspan
  rw [hz A le_rfl,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤B-A at hspan
  have hType := fifth_lev_type hA₀.le hA₁.le hBD hw hg hκ hspan
  have p' : RealizedPrefixLimit S' r F := RealizedPrefixLimit_on_subsequence p hφ
  have hN' : Tendsto (fun i => (n' i:ℝ)/r i) atTop (𝓝 (30:ℝ)) := hN.comp hφ'
  have hA' : Tendsto (fun i => (a' i:ℝ)/r i) atTop (𝓝 A) := hA.comp hφ'
  have hNO := hφ'.eventually hn
  have hNE := hφ'.eventually (hd 2 (by decide))
  have hV : Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 D) :=
    tendsto_floor_mul_div r p'.scaleTop D (by linarith)
  have hact : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hV (by linarith),p'.scaleTop.eventually
      (eventually_gt_atTop (0:ℝ))] with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hact hav hA' hV
    rw [hz A le_rfl,sub_zero] at H
    exact H
  change ∀ᶠ i in atTop, LevProfileSection (S' i) (P i) (a' i) (b i) g κ at hs
  have hB' : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) := hB
  have excluded (k : ℕ) (hk : 2*κ≤k)
      (hCong : ∀ᶠ i in atTop, (g:ℤ)∣(n' i:ℤ)-(k:ℤ)*a' i) :
      let L : ℝ := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
      30≤(k:ℝ)*A+L ∨ (k:ℝ)*B-L≤30 := by
    have hw' : Tendsto (fun i => ((0:ℕ):ℝ)/r i) atTop (𝓝 (0:ℝ)) := by
      simp only [Nat.cast_zero,zero_div]
      exact tendsto_const_nhds
    have hSource : ∀ᶠ i in atTop, PhysicalLevInput (S' i) (P i) (a' i) (b i) k (n' i) 0 g κ := by
      filter_upwards [hs,hCong] with i hi hic
      exact ⟨hi.bounds,hi.min_mem,hi.max_mem,hi.increasing,hi.included,hi.three,
        (S' i).zero_mem,Nat.zero_le _,hi.step,by simpa only [levKappa,hi.step] using hi.antiDensity,
        by simpa only [Nat.cast_zero,sub_zero] using hic⟩
    have HH := lev_limit_excludes_open_physical_band S' P a' b n' (fun _ => 0) r
      k g κ hk p'.scaleTop hA' hB' hN' hw' hmass hSource hNO
    simpa only [zero_add] using HH
  rcases hType with ⟨hg1,hk12⟩|⟨hg2,hk1⟩
  · subst g
    have hww : w≤B-A := by
      have hκR : (1:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
      have HH := mul_le_mul_of_nonneg_right hκR hw0.le
      norm_num at hspan HH
      linarith
    have hgeom := le_by_fifth_g1 hA₀.le hA₁.le hBD hw hww hk12
    have H := excluded 9 (by rcases hk12 with hh|hh <;> omega)
      (Eventually.of_forall (fun _ => Int.one_dvd _))
    norm_num only [Nat.cast_ofNat, Nat.cast_one, mul_one] at H
    rcases H with h|h
    · exact (not_lt_of_ge h) hgeom.1
    · exact (not_lt_of_ge h) hgeom.2
  · subst g κ
    have hww : 2*w≤B-A := by norm_num at hspan; exact hspan
    by_cases he : ∀ᶠ i in atTop, 2∣a' i
    · have H := excluded 9 (by decide) (by
        filter_upwards [he,hNE] with i hi hj
        change 2∣n' i at hj
        omega)
      have hgeom := le_by_fifth_g2 hA₀.le hA₁.le hBD hw hww
      norm_num at H
      rcases H with h|h <;> linarith only [hgeom.1,hgeom.2,h]
    have hfreq : ∃ᶠ i in atTop, ¬2∣a' i := not_eventually.mp he
    obtain ⟨ψ,hψ,ho⟩ := extraction_of_frequently_atTop hfreq
    have Hψ := hψ.tendsto_atTop
    let R := r ∘ ψ
    let S'' := S' ∘ ψ
    let n'' := n' ∘ ψ
    let a'' := a' ∘ ψ
    let b'' := b ∘ ψ
    let P'' := P ∘ ψ
    have p'' : RealizedPrefixLimit S'' R F := RealizedPrefixLimit_on_subsequence p' hψ
    let x (i : ℕ) := ⌊(5/2:ℝ)*R i⌋₊
    let y (i : ℕ) := ⌊(7/2:ℝ)*R i⌋₊
    have hx : Tendsto (fun i => (x i:ℝ)/R i) atTop (𝓝 (5/2:ℝ)) :=
      tendsto_floor_mul_div R p''.scaleTop _ (by norm_num)
    have hy : Tendsto (fun i => (y i:ℝ)/R i) atTop (𝓝 (7/2:ℝ)) :=
      tendsto_floor_mul_div R p''.scaleTop _ (by norm_num)
    have hdbl (j : ℕ→ℕ) (l : ℝ) (h : Tendsto (fun i => (j i:ℝ)/R i) atTop (𝓝 (l/2))) :
        Tendsto (fun i => ((2*j i:ℕ):ℝ)/R i) atTop (𝓝 l) := by
      have H := h.const_mul 2
      rw [show 2*(l/2)=l by ring] at H
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using H
    have hg := le_by_fifth_even_band hA₀.le hBD hw hww
    have hEven := fifth_mixedParity_eventually_upper_even (S:=S'') (P:=P'') a'' b'' n''
      (fun i => 2*x i) (fun i => 2*y i) p''.scaleTop (hA'.comp Hψ) (hB'.comp Hψ) (hN'.comp Hψ)
      (hdbl x 5 hx) (hdbl y 7 hy) (hmass.comp Hψ) (Hψ.eventually hs) (Hψ.eventually hNO)
      (Hψ.eventually hNE) (Eventually.of_forall ho) hg.1 hg.2
    have hxlo : ∀ᶠ i in atTop, 0<x i := by
      filter_upwards [hx.eventually (lt_mem_nhds (show (0:ℝ)<5/2 by norm_num))] with i hi
      by_contra! h
      simp only [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div,lt_self_iff_false] at hi
    have hxy : ∀ᶠ i in atTop, x i≤y i :=
      (p''.scaleTop.eventually (eventually_gt_atTop (0:ℝ))).mono (fun i hi =>
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) hi.le))
    have HT := repeated_even_endpoint_bound p'' x y n'' 5 (by decide) (U:=5) (V:=7)
      hxlo hxy (Hψ.eventually hNO) (Hψ.eventually hNE) hEven hx hy (hN'.comp Hψ)
    norm_num at HT
    have hL : B-A≤3/4 := by linarith
    change F 5=w at h5
    linarith only [HT,hL,h5,hww,hbad]

end JSP000299
