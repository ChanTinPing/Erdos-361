import JSP000299.Certificates.CentralBase0Closure
import JSP000299.SemigroupWindowLimit
import Mathlib.Data.Finset.Max

open Filter Topology
open scoped Classical

namespace JSP000299.Certificates

private theorem shifted_two_slice_card
    (S : AddSubmonoid ℕ) {a u v m : ℕ}
    (haS : a∈S) (hau : a≤u) (hav : a≤v) (ham : a≤m)
    (hmax : ∀ x, x∈S → x≤v → x≤m) :
    (((Finset.Icc a u).filter (·∈S)).card : ℤ) +
      (((Finset.Icc a v).filter (·∈S)).card : ℤ) - 1 ≤
      (((Finset.Icc (2*a) (u+m)).filter (·∈S)).card : ℤ) := by
  classical
  let P := (Finset.Icc a u).filter (·∈S)
  let Q := (Finset.Icc a v).filter (·∈S)
  let R := (Finset.Icc (2*a) (u+m)).filter (·∈S)
  have haP : a∈P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hau⟩,haS⟩
  have haQ : a∈Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hav⟩,haS⟩
  let b := P.max' ⟨a,haP⟩
  have hbP : b∈P := Finset.max'_mem P _
  obtain ⟨hbI,hbS⟩ := Finset.mem_filter.mp hbP
  have hab := (Finset.mem_Icc.mp hbI).1
  have hbu := (Finset.mem_Icc.mp hbI).2
  let U := P.image (fun x => x+a)
  let V := (Q.erase a).image (fun y => b+y)
  have hU : U⊆R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxI,hxs⟩ := Finset.mem_filter.mp hx
    have hh := Finset.mem_Icc.mp hxI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,S.add_mem hxs haS⟩
  have hV : V⊆R := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyI,hys⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
    have hh := Finset.mem_Icc.mp hyI
    have hym := hmax y hys hh.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,S.add_mem hbS hys⟩
  have hdis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro z hzu hzv
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hzu
    obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hzv
    have hxMax : x≤b := Finset.le_max' P x hx
    have hya := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1).1
    have hne := Finset.ne_of_mem_erase hy
    omega
  have hUcard : U.card=P.card := Finset.card_image_of_injective P (fun _ _ h => Nat.add_right_cancel h)
  have hVcard : V.card=(Q.erase a).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have h := Finset.card_le_card (Finset.union_subset hU hV)
  rw [Finset.card_union_of_disjoint hdis,hUcard,hVcard,Finset.card_erase_of_mem haQ] at h
  change (P.card:ℤ)+(Q.card:ℤ)-1 ≤ (R.card:ℤ)
  have hq0 : 0<Q.card := Finset.card_pos.mpr ⟨a,haQ⟩
  have hz : ((P.card+(Q.card-1):ℕ):ℤ) ≤ (R.card:ℤ) := by exact_mod_cast h
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1≤Q.card),Nat.cast_one] at hz
  omega

local notation "C₀" => ((37 : ℝ)/9)

/-- Genuine two-slice growth in the early central prefix. Both source
intervals can meet the moving cap at equality. The right endpoint uses the
actual early maximum, not a guessed fixed support end. -/
theorem central_two_slice_growth
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m : ℕ→ℕ) {A M t u : ℝ}
    (hA : 0<A) (hAM : A<M) (hC3 : 3*A<C₀)
    (htLo : A<t) (huLo : A<u) (htHi : t≤C₀-3*A) (huHi : u≤C₀-3*A)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (haS : ∀ᶠ i in atTop, a i∈S i)
    (hmin : ∀ᶠ i in atTop, ∀ x, x∈S i → 0<x → a i≤x)
    (hmax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x, x∈S i → x≤centralEarlyCap scale a i → x≤m i) :
    F t+F u ≤ F (t+M)-F (2*A) := by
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
  let x (i : ℕ) := 2*a i
  let y (i : ℕ) := Q t i+m i
  have hx : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 (2*A)) := by
    simpa only [x,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using ha.const_mul 2
  have hy : Tendsto (fun i => (y i:ℝ)/scale i) atTop (𝓝 (t+M)) := by
    simpa only [y,Nat.cast_add,add_div] using ht.add hm
  have hxp : ∀ᶠ i in atTop, 0<x i := hapos.mono (by intro i hi; dsimp [x]; omega)
  have hxy : ∀ᶠ i in atTop, x i≤y i := by
    filter_upwards [hat,ham] with i hi hj
    dsimp [x,y]; omega
  have hF0 := realized_prefix_vanish_to_least p a hmin ha A le_rfl
  have L := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p a (Q t) hapos hat ha ht
  have M' := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p a (Q u) hapos hau ha hu
  have R := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p x y hxp hxy hx hy
  have h1 : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hlim := (L.add M').sub h1
  rw [hF0,sub_zero,sub_zero,sub_zero] at hlim
  apply le_of_tendsto_of_tendsto hlim R
  filter_upwards [hpos,haS,hat,hau,ham,hmax] with i hi hs hu1 hu2 hm' he
  have hf := shifted_two_slice_card (S i) hs hu1 hu2 hm'
    (fun z hz hzQ => he.2 z hz (hzQ.trans (min_le_left _ _)))
  have hf' : (((Finset.Icc (a i) (Q t i)).filter (·∈S i)).card:ℝ) +
      (((Finset.Icc (a i) (Q u i)).filter (·∈S i)).card:ℝ) - 1 ≤
      (((Finset.Icc (x i) (y i)).filter (·∈S i)).card:ℝ) := by
    exact_mod_cast hf
  simpa only [←add_div,←sub_div] using div_le_div_of_nonneg_right hf' hi.le

end JSP000299.Certificates
