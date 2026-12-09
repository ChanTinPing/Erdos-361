import JSP000299.LevSelectedWindowLimit
import JSP000299.DenseIntervalAddition
import JSP000299.Certificates.CentralDenseMixed

open Filter Topology
open scoped Classical

namespace JSP000299

/-- There exist actual integer intervals, with the stated normalized
endpoint limits, all of whose points are selected. -/
def CompletePhysicalInterval (S : ℕ→AddSubmonoid ℕ) (r : ℕ→ℝ) (U V : ℝ) : Prop :=
  ∃ l v : ℕ→ℕ,
    Tendsto (fun i => (l i:ℝ)/r i) atTop (𝓝 U) ∧
    Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 V) ∧
    ∀ᶠ i in atTop, ∀ x∈Finset.Icc (l i) (v i), x∈S i

theorem CompletePhysicalInterval.avoid
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {U V N : ℝ}
    (h : CompletePhysicalInterval S r U V) (n : ℕ→ℕ)
    (hr : Tendsto r atTop atTop) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hV : N<V) : N≤U := by
  by_contra! hU
  obtain ⟨l,v,hl,hv,hsel⟩ := h
  have H : ∀ᶠ i in (atTop : Filter ℕ), False := by
    filter_upwards [hsel,hn,hl.eventually_lt hN hU,hN.eventually_lt hv hV,
      hr.eventually (eventually_gt_atTop (0:ℝ))] with i hs hi hleft hright hr'
    apply hi
    apply hs _ (Finset.mem_Icc.mpr ⟨?_,?_⟩)
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hr').mp hleft).le
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hr').mp hright).le
  obtain ⟨_,hfalse⟩ := H.exists
  exact hfalse

theorem tendsto_toNat_quotient_of_pos
    {r : ℕ→ℝ} {f : ℕ→ℤ} {x : ℝ} (hx : 0<x)
    (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun i => (f i:ℝ)/r i) atTop (𝓝 x)) :
    Tendsto (fun i => ((f i).toNat:ℝ)/r i) atTop (𝓝 x) ∧
    ∀ᶠ i in atTop, 0≤f i := by
  have hp : ∀ᶠ i in atTop, 0≤f i := by
    filter_upwards [hf.eventually (lt_mem_nhds hx),hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi hr'
    change 0<(f i:ℝ)/r i at hi
    have H : 0<(f i:ℝ) := by have HH := (lt_div_iff₀ hr').mp hi; linarith only [HH]
    exact_mod_cast H.le
  refine ⟨hf.congr' ?_,hp⟩
  filter_upwards [hp] with i hi
  exact congrArg (fun y : ℤ => (y:ℝ)/r i) (Int.toNat_of_nonneg hi).symm

/-- The physical (unshifted) Lev interval forms a true integer seed.
The right endpoint is only required to have positive limiting position;
the interval need not be wide for this lemma. -/
theorem rankOne_lev_physicalInterval
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ}
    {a b : ℕ→ℕ} {A B w : ℝ} (k : ℕ) (hk : 2≤k)
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 1)
    (hlo : 0<(k:ℝ)*A+2*(B-A-w)) (hhi : 0<(k:ℝ)*B-2*(B-A-w)) :
    CompletePhysicalInterval S r ((k:ℝ)*A+2*(B-A-w)) ((k:ℝ)*B-2*(B-A-w)) := by
  let d (i : ℕ) := levLeftOffset (P i) (a i) (b i)
  let L (i : ℕ) : ℤ := (k:ℤ)*(a i:ℤ)+d i
  let R (i : ℕ) : ℤ := (k:ℤ)*(b i:ℤ)-d i
  have hd := lev_profile_physicalOffset_tendsto hr ha hb hw hsrc
  have hd' : Tendsto (fun i => (d i:ℝ)/r i) atTop (𝓝 (2*(B-A-w))) := by
    norm_num at hd
    convert hd using 2 <;> ring
  have hhL : Tendsto (fun i => (L i:ℝ)/r i) atTop (𝓝 ((k:ℝ)*A+2*(B-A-w))) := by
    simpa only [L,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc]
      using (ha.const_mul (k:ℝ)).add hd'
  have hhR : Tendsto (fun i => (R i:ℝ)/r i) atTop (𝓝 ((k:ℝ)*B-2*(B-A-w))) := by
    simpa only [R,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_div,mul_div_assoc]
      using (hb.const_mul (k:ℝ)).sub hd'
  obtain ⟨hL,hLn⟩ := tendsto_toNat_quotient_of_pos hlo hr hhL
  obtain ⟨hR,hRn⟩ := tendsto_toNat_quotient_of_pos hhi hr hhR
  refine ⟨fun i => (L i).toNat,fun i => (R i).toNat,hL,hR,?_⟩
  filter_upwards [hsrc,hLn,hRn] with i hi h1 h2
  intro x hx
  have hxl : ((L i).toNat:ℤ)≤(x:ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
  have hxr : (x:ℤ)≤((R i).toNat:ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hx).2
  rw [Int.toNat_of_nonneg h1] at hxl
  rw [Int.toNat_of_nonneg h2] at hxr
  apply lev_physical_band_forces_semigroup_mem (S i) (P i) (h:=k) (w:=0) hi.bounds
    hi.min_mem hi.max_mem hi.increasing hi.included hi.three (S i).zero_mem (by omega)
  · have ht : ((b i-a i)/levStep (P i) (a i)-1)/((P i).card-2)=1 := hi.antiDensity
    rw [ht]
    simpa using hk
  · simp [hi.step]
  · rw [hi.step]
    exact Finset.mem_Icc.mpr ⟨by simpa only [L,d,Nat.cast_zero,zero_add,Nat.cast_one,one_mul] using hxl,
      by simpa only [R,d,Nat.cast_zero,zero_add,Nat.cast_one,one_mul] using hxr⟩

private theorem hole_count_tendsto
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ}
    {a b : ℕ→ℕ} {A B w : ℝ} {g κ : ℕ}
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ) :
    Tendsto (fun i => (((Finset.Icc (a i) (b i))\P i).card:ℝ)/r i) atTop (𝓝 (B-A-w)) := by
  have hinv : Tendsto (fun i => 1/r i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hr
  have H := ((hb.sub ha).add hinv).sub hw
  simp only [add_zero] at H
  apply H.congr'
  filter_upwards [hsrc] with i hi
  rw [Finset.card_sdiff_of_subset hi.bounds,Nat.cast_sub (Finset.card_le_card hi.bounds),
    Nat.card_Icc,Nat.cast_sub (show a i≤b i+1 from hi.increasing.le.trans (Nat.le_succ _)),Nat.cast_add,Nat.cast_one]
  ring

/-- Add the whole physical span of a true section whose limiting hole
count is smaller than the seed width. -/
theorem CompletePhysicalInterval.add_lev_section
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {U V : ℝ}
    (h : CompletePhysicalInterval S r U V)
    {Q : ℕ→Finset ℕ} {a b : ℕ→ℕ} {A B w : ℝ} {g κ : ℕ}
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((Q i).card:ℝ)/r i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (Q i) (a i) (b i) g κ)
    (hwide : B-A-w<V-U) :
    CompletePhysicalInterval S r (U+A) (V+B) := by
  obtain ⟨l,v,hl,hv,hsel⟩ := h
  let holes (i : ℕ) := (Finset.Icc (a i) (b i)\Q i).card
  have hd : Tendsto (fun i => (holes i:ℝ)/r i) atTop (𝓝 (B-A-w)) :=
    hole_count_tendsto hr ha hb hw hsrc
  refine ⟨fun i => l i+a i,fun i => v i+b i,?_,?_,?_⟩
  · simpa only [Nat.cast_add,add_div] using hl.add ha
  · simpa only [Nat.cast_add,add_div] using hv.add hb
  · filter_upwards [hsrc,hsel,hd.eventually_lt (hv.sub hl) hwide,
      hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi hsel' hδ hs
    intro x hx
    have H : (holes i:ℝ)<(v i:ℝ)-(l i:ℝ) := by
      apply (div_lt_div_iff_of_pos_right hs).mp
      simpa only [sub_div] using hδ
    have hH : (l i:ℝ)+(holes i:ℝ)≤(v i:ℝ) := by linarith only [H]
    have hH' : l i+holes i≤v i := by exact_mod_cast hH
    exact add_complete_interval_of_hole_bound (S i) (Q i) hi.min_mem hi.max_mem hi.bounds hi.included
      hsel' (d:=holes i) le_rfl (by omega) (by omega) hx

/-- The sharp two-fold physical interval with twice the actual holes at
each endpoint (no Lev parameter restriction). -/
theorem pair_physicalInterval
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {r : ℕ→ℝ}
    {a b : ℕ→ℕ} {A B w : ℝ} {g κ : ℕ}
    (hr : Tendsto r atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hb : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hspan : 2*(B-A-w)<B-A) (hhi : 0<2*B-2*(B-A-w)) :
    CompletePhysicalInterval S r (2*A+2*(B-A-w)) (2*B-2*(B-A-w)) := by
  let d (i : ℕ) := (Finset.Icc (a i) (b i)\P i).card
  let Ω (i : ℕ) : ℤ := 2*(b i:ℤ)-2*(d i:ℤ)
  have hd : Tendsto (fun i => (d i:ℝ)/r i) atTop (𝓝 (B-A-w)) :=
    hole_count_tendsto hr ha hb hw hsrc
  have hΩ : Tendsto (fun i => (Ω i:ℝ)/r i) atTop (𝓝 (2*B-2*(B-A-w))) := by
    simpa only [Ω,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,sub_div,mul_div_assoc]
      using (hb.const_mul (2:ℝ)).sub (hd.const_mul (2:ℝ))
  obtain ⟨hR,hRn⟩ := tendsto_toNat_quotient_of_pos hhi hr hΩ
  refine ⟨fun i => 2*a i+2*d i,fun i => (Ω i).toNat,?_,hR,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]
      using (ha.const_mul (2:ℝ)).add (hd.const_mul (2:ℝ))
  · filter_upwards [hsrc,hRn,(hd.const_mul (2:ℝ)).eventually_lt (hb.sub ha) hspan,
      hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi hΩ' hs hr'
    intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_Icc.mp hx
    have hspanR : (2:ℝ)*(d i:ℝ)<(b i:ℝ)-(a i:ℝ) := by
      apply (div_lt_div_iff_of_pos_right hr').mp
      simpa only [sub_div,mul_div_assoc] using hs
    have hspanR' : (a i:ℝ)+2*(d i:ℝ)≤(b i:ℝ) := by linarith
    have hspan' : a i+2*d i≤b i := by exact_mod_cast hspanR'
    have hX : (x:ℤ)≤(Ω i).toNat := by exact_mod_cast hx2
    rw [Int.toNat_of_nonneg hΩ'] at hX
    have hx' : x+2*d i≤2*b i := by dsimp only [Ω] at hX; omega
    obtain ⟨y,hy,z,hz,rfl⟩ := Certificates.CentralDense.pair_mem_of_holes (z:=x)
      (P i) (P i) hi.bounds hi.bounds hi.increasing.le hi.increasing.le
      (by rw [min_self]; change d i+d i≤b i-a i; omega)
      (by change a i+a i+d i+d i≤x; omega)
      (by change x+d i+d i≤b i+b i; omega)
    exact (S i).add_mem (hi.included y hy) (hi.included z hz)

end JSP000299
