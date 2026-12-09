import JSP000299.LevDensityOne
import JSP000299.LevSemigroup

open scoped Pointwise

namespace JSP000299

private theorem integerFolds_eq_addFolds (B : Finset ℤ) (k : ℕ) :
    integerFolds B k = addFolds B k := by
  induction k with
  | zero => rfl
  | succ k ih => change B+integerFolds B k = B+addFolds B k; rw [ih]

/-- A finite endpoint bound for an arbitrary genuine semigroup window,
with repetitions allowed and an actual extra shift w. After division by
the fold count, the additive error is at most one integer, uniformly in
every endpoint and even with odd targets. -/
theorem repeated_endpoint_bound (S : AddSubmonoid ℕ) (P : Finset ℕ)
    {u v n w k : ℕ} (huv : u≤v) (hP : P ⊆ Finset.Icc u v)
    (hPS : ∀ x ∈ P, x ∈ S) (hw : w∈S) (hn : n∉S) (hk : 2≤k) :
    (P.card : ℤ)*(k : ℤ) ≤
      max ((n : ℤ)-(w : ℤ)-(k : ℤ)*(u : ℤ))
        ((k : ℤ)*(v : ℤ)-((n : ℤ)-(w : ℤ)))+(k : ℤ) := by
  classical
  let K : ℤ := k
  let t : ℤ := (n : ℤ)-(w : ℤ)
  let R := max (t-K*u) (K*v-t)
  change (P.card : ℤ)*K ≤ R+K
  have hK : 2 ≤ K := by dsimp only [K]; exact_mod_cast hk
  have huv' : (u : ℤ)≤(v : ℤ) := by exact_mod_cast huv
  have hR : 0 ≤ R := by
    have hb := mul_le_mul_of_nonneg_left huv' (show 0≤K by omega)
    have h₁ := le_max_left (t-K*u) (K*v-t)
    have h₂ := le_max_right (t-K*u) (K*v-t)
    omega
  by_contra! H
  have hp : 2≤P.card := by
    by_contra! hp
    have hh : (P.card : ℤ)≤1 := by exact_mod_cast (show P.card≤1 by omega)
    have hm := mul_le_mul_of_nonneg_right hh (show 0≤K by omega)
    rw [one_mul] at hm
    omega
  let hPn : P.Nonempty := Finset.card_pos.mp (by omega)
  let a := P.min' hPn
  let b := P.max' hPn
  have ha : a∈P := Finset.min'_mem _ _
  have hb : b∈P := Finset.max'_mem _ _
  have haAll (x : ℕ) (hx : x∈P) : a≤x := Finset.min'_le _ _ hx
  have hbAll (x : ℕ) (hx : x∈P) : x≤b := Finset.le_max' _ _ hx
  have hab : a < b := by
    by_contra! hab
    have hsub : P ⊆ {a} := fun x hx => Finset.mem_singleton.mpr
      (by have h₁ := haAll x hx; have h₂ := hbAll x hx; omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    omega
  let l := b-a
  let A := P.image (fun x => x-a)
  have hl0 : 0<l := by dsimp only [l]; omega
  have hLA : (l : ℤ)=(b : ℤ)-(a : ℤ) := Nat.cast_sub hab.le
  have hAC : A.card=P.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := haAll x hx
    have hy' := haAll y hy
    change x-a=y-a at hxy
    omega
  have hnorm : A ⊆ Finset.Icc 0 l := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hy' := hbAll y hy
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.sub_le_sub_right hy' a⟩
  have hA0 : 0∈A := Finset.mem_image.mpr ⟨a,ha,Nat.sub_self _⟩
  have hAL : l∈A := Finset.mem_image.mpr ⟨b,hb,rfl⟩
  have hAff (x : ℕ) (hx : x∈A) : a+1*x∈S := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := haAll y hy
    rw [one_mul, Nat.add_sub_of_le h]
    exact hPS y hy
  have hu : (u : ℤ)≤(a : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp (hP ha)).1
  have hv : (b : ℤ)≤(v : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp (hP hb)).2
  let q : ℤ := t-K*a
  let d : ℤ := (l : ℤ)-(A.card : ℤ)+1
  have hdu : 0≤d := by
    have hcard : A.card≤l+1 := by
      simpa only [Nat.card_Icc,Nat.sub_zero] using Finset.card_le_card hnorm
    have hh : (A.card:ℤ)≤(l:ℤ)+1 := by exact_mod_cast hcard
    dsimp only [d]; omega
  have hdu₁ : d*K<q := by
    have hm := mul_le_mul_of_nonneg_left hv (show 0≤K by omega)
    have hmax := le_max_right (t-K*u) (K*v-t)
    dsimp only [d,q]
    rw [hAC,hLA]
    nlinarith only [hm,hmax,H]
  have hdu₂ : d*K<K*l-q := by
    have hm := mul_le_mul_of_nonneg_left hu (show 0≤K by omega)
    have hmax := le_max_left (t-K*u) (K*v-t)
    have hq : q≤t-K*u := by dsimp only [q]; omega
    dsimp only [d]
    rw [hAC]
    nlinarith only [hq,hmax,H]
  have hdDense : 2*d < (l : ℤ) := by
    apply lt_of_mul_lt_mul_right _ (show 0<K by omega).le
    nlinarith only [hdu₁,hdu₂]
  have hDense : l < 2*(A.card-1) := by
    have hAcard : (1:ℕ)≤A.card := by omega
    have hh : (l : ℤ)<2*((A.card-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hAcard,Nat.cast_one]
      dsimp only [d] at hdDense
      omega
    exact_mod_cast hh
  have hdK := mul_le_mul_of_nonneg_left hK hdu
  rw [mul_comm d 2] at hdK
  have hdform : 2*d = 2*(l : ℤ)-2*(A.card : ℤ)+2 := by dsimp only [d]; ring
  have hqFold := dense_normalized_integer_folds A hl0 hnorm hA0 hAL hDense k hk
    (show q ∈ Finset.Icc (2*(l : ℤ)-2*(A.card : ℤ)+2)
      ((k : ℤ)*(l : ℤ)-(2*(l : ℤ)-2*(A.card : ℤ)+2)) by
        rw [← hdform]
        change q ∈ Finset.Icc (2*d) (K*l-2*d)
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [integerFolds_eq_addFolds,← cast_image_addFolds] at hqFold
  obtain ⟨z,hz,hzq⟩ := Finset.mem_image.mp hqFold
  have hsum := S.add_mem hw (addFold_affine_mem S A a 1 hAff k hz)
  have he : n=w+(k*a+1*z) := by
    apply Int.ofNat_injective
    change (n : ℤ) = ((w+(k*a+1*z) : ℕ) : ℤ)
    push_cast
    dsimp only [q,t,K] at hzq
    omega
  exact hn (he.symm ▸ hsum)

end JSP000299
