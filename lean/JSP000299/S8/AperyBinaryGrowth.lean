import JSP000299.S8.EarlyWindow

open Filter Topology
open scoped Classical Pointwise
namespace JSP000299
open Certificates

theorem apery_binary_card_growth (S : AddSubmonoid ℕ) {a u v w n K : ℕ} [NeZero a]
    (ha : a∈S) (hn : n∉S) (hw : u+v≤w) (hwn : w<n+a)
    (hdiv : ∀ d : ℕ,0<d→d≤K→d∣n) :
    (aperyPrefix S a u).card+(aperyPrefix S a v).card≤(aperyPrefix S a w).card+a/(K+1) := by
  let R := [(aperyPrefix S a u),(aperyPrefix S a v)]
  have hz : ∀ s∈R, (0:ZMod a)∈s := by
    intro s hs
    simp only [R,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> exact aperyPrefix_zero_mem _ _ _
  have hr := row_card_sum_le R hz
  change _≤(rowSum R).card+_*(rowSum R).addStab.card at hr
  have H : aperySum S a [u,v]=rowSum R := by rw [aperySum_eq_rowSum]; rfl
  have hN : (n:ZMod a)∉rowSum R := by
    rw [←H]
    exact aperySum_avoids_target S a n [u,v] ha hn (by simpa using hw.trans_lt hwn)
  have hS := zmod_addStab_card_le_of_omitted_cast (rowSum R) (zero_mem_rowSum R hz) n K hN hdiv
  have hCD : (rowSum R).card≤(aperyPrefix S a w).card := by
    apply Finset.card_le_card
    intro x hx
    rw [←H] at hx
    obtain ⟨z,hz,hzL,hzR⟩ := aperySum_mem_has_witness S a [u,v] hx
    refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,hz⟩,hzR⟩
    exact (by simpa using hzL : z≤u+v).trans hw
  simp only [R,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil,show 2-1=(1:ℕ) by decide,one_mul,add_zero] at hr
  exact hr.trans (Nat.add_le_add hCD hS)

private theorem eventual_binary_small_dvd (n : ℕ→ℕ)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ d : ℕ,0<d→d≤K→d∣n i := by
  induction K with
  | zero => exact Eventually.of_forall (by intro _ _ _ _; omega)
  | succ K ih =>
    filter_upwards [ih,hd (K+1) (by omega)] with i h h'
    intro d hd0 hd1
    by_cases hk : d≤K
    · exact h d hd0 hk
    · rwa [show d=K+1 by omega]

/-- True two-term growth between arbitrary nonnegative Apéry sublevels.
The total threshold may attain the receiving threshold exactly. -/
theorem realized_apery_binary_growth
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {N A u v w : ℝ}
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hu : 0≤u) (hv : 0≤v) (hW : u+v≤w) (hwN : w<N) :
    aperyMass F A u+aperyMass F A v≤aperyMass F A w := by
  let T (x : ℝ) (i : ℕ) := ⌊x*r i⌋₊
  let Q (x : ℝ) (i : ℕ) := (aperyPrefix (S i) (a i) (T x i)).card
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hw : 0≤w := by linarith only [hu,hv,hW]
  have ht (x : ℝ) (h : 0≤x) := tendsto_floor_mul_div r p.scaleTop x h
  have hQ (x : ℝ) (h : 0≤x) : Tendsto (fun i => (Q x i:ℝ)/r i) atTop (𝓝 (aperyMass F A x)) :=
    tendsto_apery_of_prefixLimit p (ht x h) ha0 ha hA
  have hwlt := (ht w hw).eventually_lt hN hwN
  have hfin (K : ℕ) : aperyMass F A u+aperyMass F A v≤aperyMass F A w+A/((K:ℝ)+1) := by
    apply le_of_tendsto_of_tendsto ((hQ u hu).add (hQ v hv))
      ((hQ w hw).add (hA.div_const ((K:ℝ)+1)))
    filter_upwards [hn,ha0,ha,hpos,hwlt,eventual_binary_small_dvd n hd K] with i hni haz hai hri hwi hdi
    letI : NeZero (a i) := ⟨haz.ne'⟩
    have hsum : T u i+T v i≤T w i := by
      apply Nat.le_floor
      rw [Nat.cast_add]
      have H₁ := Nat.floor_le (mul_nonneg hu hri.le)
      have H₂ := Nat.floor_le (mul_nonneg hv hri.le)
      have H₃ := mul_le_mul_of_nonneg_right hW hri.le
      change (T u i:ℝ)≤u*r i at H₁
      change (T v i:ℝ)≤v*r i at H₂
      linarith only [H₁,H₂,H₃]
    have hTw : T w i<n i := by exact_mod_cast (div_lt_div_iff_of_pos_right hri).mp hwi
    have H := apery_binary_card_growth (S i) hai hni hsum (by omega) hdi
    have HR : (Q u i:ℝ)+(Q v i:ℝ)≤(Q w i:ℝ)+((a i/(K+1):ℕ):ℝ) := by exact_mod_cast H
    have hδ : ((a i/(K+1):ℕ):ℝ)≤(a i:ℝ)/((K:ℝ)+1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self (a i) (K+1)
    have H' := div_le_div_of_nonneg_right (HR.trans (add_le_add (le_refl _) hδ)) hri.le
    simpa only [Pi.add_apply,add_div,show ∀ a b c : ℝ,a/b/c=a/c/b from fun _ _ _=>by ring] using H'
  have H : Tendsto (fun K : ℕ => A/((K:ℝ)+1)) atTop (𝓝 0) := by
    have H : Tendsto (fun K : ℕ => (K:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp H).const_mul A
  have HH := (tendsto_const_nhds (x:=aperyMass F A w)).add H
  rw [add_zero] at HH
  exact le_of_tendsto_of_tendsto tendsto_const_nhds HH (Eventually.of_forall hfin)

end JSP000299
