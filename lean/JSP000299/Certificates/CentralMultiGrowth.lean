import JSP000299.Certificates.CentralGrowth
import Mathlib.Combinatorics.Additive.CauchyDavenport

open Filter Topology
open scoped Classical Pointwise

namespace JSP000299.Certificates

/-- Ordered Cauchy--Davenport applied repeatedly to genuine finite slices.
(k) counts the extra early summands. -/
private theorem shifted_multi_slice_card
    (S : AddSubmonoid ℕ) (k : ℕ) {a u v m : ℕ}
    (haS : a∈S) (hau : a≤u) (hav : a≤v) (ham : a≤m)
    (hmax : ∀ x, x∈S → x≤v → x≤m) :
    ((Finset.Icc a u).filter (·∈S)).card +
      k*(((Finset.Icc a v).filter (·∈S)).card-1) ≤
      ((Finset.Icc ((k+1)*a) (u+k*m)).filter (·∈S)).card := by
  classical
  let P := (Finset.Icc a u).filter (·∈S)
  let Q := (Finset.Icc a v).filter (·∈S)
  let R (j : ℕ) := (Finset.Icc ((j+1)*a) (u+j*m)).filter (·∈S)
  have hQ : Q.Nonempty :=
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hav⟩,haS⟩⟩
  have hR (j : ℕ) : (R j).Nonempty := by
    refine ⟨(j+1)*a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,?_⟩,?_⟩⟩
    · rw [Nat.add_mul,one_mul]
      have hb := Nat.mul_le_mul_left j ham
      omega
    · simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem haS (j+1)
  have hsub (j : ℕ) : R j+Q ⊆ R (j+1) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hx,hxS⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyS⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxL,hxH⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hyL,hyH⟩ := Finset.mem_Icc.mp hy
    have hym := hmax y hyS hyH
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,S.add_mem hxS hyS⟩
    · rw [Nat.add_mul]
      omega
    · rw [Nat.add_mul,one_mul]
      omega
  change P.card+k*(Q.card-1)≤(R k).card
  induction k with
  | zero => simp [P,R]
  | succ j ih =>
    have hdc := cauchy_davenport_add_of_linearOrder_isCancelAdd (hR j) hQ
    have hStep := hdc.trans (Finset.card_le_card (hsub j))
    have hqc : 0<Q.card := Finset.card_pos.mpr hQ
    rw [Nat.succ_mul]
    omega

local notation "C₀" => ((37 : ℝ)/9)

/-- Genuine iterated slice growth in the early central prefix. Both source
intervals can meet the moving cap at equality. The right endpoint uses the
actual early maximum, not a guessed fixed support end. -/
theorem central_multi_slice_growth
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m : ℕ→ℕ) (k : ℕ) {A M t u : ℝ}
    (hA : 0<A) (hAM : A<M) (hC3 : 3*A<C₀)
    (htLo : A<t) (huLo : A<u) (htHi : t≤C₀-3*A) (huHi : u≤C₀-3*A)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (haS : ∀ᶠ i in atTop, a i∈S i)
    (hmin : ∀ᶠ i in atTop, ∀ x, x∈S i → 0<x → a i≤x)
    (hmax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x, x∈S i → x≤centralEarlyCap scale a i → x≤m i) :
    F t+(k:ℝ)*F u ≤ F (t+(k:ℝ)*M)-F (((k:ℝ)+1)*A) := by
  let E := centralEarlyCap scale a
  let Q (s : ℝ) (i : ℕ) := min (E i) ⌊s*scale i⌋₊
  have hE : Tendsto (fun i => (E i:ℝ)/scale i) atTop (𝓝 (C₀-3*A)) :=
    tendsto_integer_earlyCap a p.scaleTop (by norm_num) hC3 ha
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hQ (s : ℝ) (hlo : 0≤s) (hhi : s≤C₀-3*A) :
      Tendsto (fun i => (Q s i:ℝ)/scale i) atTop (𝓝 s) := by
    have hS := JSP000299.tendsto_floor_mul_div scale p.scaleTop s hlo
    have hF := hE.min hS
    rw [min_eq_right hhi] at hF
    apply hF.congr'
    filter_upwards [hpos] with i hi
    have hmono : Monotone (fun z : ℝ => z/scale i) :=
      fun _ _ h => div_le_div_of_nonneg_right h hi.le
    simp only [Q,Nat.cast_min]
    exact hmono.map_min.symm
  have ht := hQ t (hA.le.trans htLo.le) htHi
  have hu := hQ u (hA.le.trans huLo.le) huHi
  have hapos : ∀ᶠ i in atTop, 0<a i := by
    filter_upwards [ha.eventually (lt_mem_nhds hA)] with i hi
    by_contra! h
    have hz : a i=0 := by omega
    simpa only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] using hi
  have hnle (x y : ℕ→ℕ) {X Y : ℝ} (hxy : X<Y)
      (hx : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 X))
      (hy : Tendsto (fun i => (y i:ℝ)/scale i) atTop (𝓝 Y)) :
      ∀ᶠ i in atTop, x i≤y i := by
    filter_upwards [hx.eventually_lt hy hxy,hpos] with i hi hsi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hsi).1 hi).le
  have hat := hnle a (Q t) htLo ha ht
  have hau := hnle a (Q u) huLo ha hu
  have ham := hnle a m hAM ha hm
  let x (i : ℕ) := (k+1)*a i
  let y (i : ℕ) := Q t i+k*m i
  have hx : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 (((k:ℝ)+1)*A)) := by
    simpa only [x,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_div_assoc] using ha.const_mul ((k:ℝ)+1)
  have hy : Tendsto (fun i => (y i:ℝ)/scale i) atTop (𝓝 (t+(k:ℝ)*M)) := by
    simpa only [y,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc] using ht.add (hm.const_mul (k:ℝ))
  have hxp : ∀ᶠ i in atTop, 0<x i := hapos.mono (by intro i hi; exact Nat.mul_pos (by omega) hi)
  have hxy : ∀ᶠ i in atTop, x i≤y i := by
    filter_upwards [hat,ham] with i hi hj
    dsimp only [x,y]
    rw [Nat.add_mul,one_mul]
    simpa only [add_comm] using add_le_add (Nat.mul_le_mul_left k hj) hi
  have hF0 := realized_prefix_vanish_to_least p a hmin ha A le_rfl
  have L := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p a (Q t) hapos hat ha ht
  have M' := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p a (Q u) hapos hau ha hu
  have R := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p x y hxp hxy hx hy
  have h1 : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hlim := L.add ((M'.sub h1).const_mul (k:ℝ))
  rw [hF0,sub_zero,sub_zero,sub_zero] at hlim
  apply le_of_tendsto_of_tendsto hlim R
  filter_upwards [hpos,haS,hat,hau,ham,hmax] with i hi hs hu1 hu2 hm' he
  have hf := shifted_multi_slice_card (S i) k hs hu1 hu2 hm'
    (fun z hz hzQ => he.2 z hz (hzQ.trans (min_le_left _ _)))
  have hcard : 1≤((Finset.Icc (a i) (Q u i)).filter (·∈S i)).card :=
    Finset.card_pos.mpr ⟨a i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hu2⟩,hs⟩⟩
  have hf' : (((Finset.Icc (a i) (Q t i)).filter (·∈S i)).card:ℝ) +
      (k:ℝ)*((((Finset.Icc (a i) (Q u i)).filter (·∈S i)).card:ℝ) - 1) ≤
      (((Finset.Icc (x i) (y i)).filter (·∈S i)).card:ℝ) := by
    have h : (((((Finset.Icc (a i) (Q t i)).filter (·∈S i)).card +
      k*(((Finset.Icc (a i) (Q u i)).filter (·∈S i)).card-1) : ℕ) : ℝ)) ≤
      (((Finset.Icc (x i) (y i)).filter (·∈S i)).card:ℝ) := by exact_mod_cast hf
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hcard,Nat.cast_one] using h
  simpa only [←sub_div,←add_div,←mul_div_assoc] using div_le_div_of_nonneg_right hf' hi.le

end JSP000299.Certificates
