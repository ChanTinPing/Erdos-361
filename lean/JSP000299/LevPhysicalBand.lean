import JSP000299.LevNormalize

open scoped Pointwise

namespace JSP000299

/-- The exact left exclusion width in normalized integer units, with the
canonical floor anti-density. Use the physical step to recover original units. -/
def levLeftOffset (P : Finset ℕ) (a b : ℕ) : ℤ :=
  let l := (b-a)/levStep P a
  let κ := (l-1)/(P.card-2)
  (κ : ℤ) * (2*(l : ℤ) - ((κ : ℤ)+1)*((P.card-2 : ℕ) : ℤ) - 2)

theorem lev_finite_subset_forces_semigroup_mem_with_shift
    (S : AddSubmonoid ℕ) (P : Finset ℕ) {a b h n w : ℕ}
    (hP : P ⊆ Finset.Icc a b) (ha : a ∈ P) (hb : b ∈ P) (hab : a < b)
    (hPS : ∀ x ∈ P, x ∈ S) (hp : 3 ≤ P.card) (hw : w ∈ S) (hwn : w ≤ n)
    (t : ℤ) (ht : (n : ℤ) = (w : ℤ) + (h : ℤ)*a + (levStep P a : ℤ)*t)
    (hh : 2 * (((b-a)/levStep P a - 1)/(P.card - 2)) ≤ h)
    (htI : t ∈ Finset.Icc (levLeftOffset P a b) ((h : ℤ)*((b-a)/levStep P a : ℕ) -
      levLeftOffset P a b)) :
    n ∈ S := by
  have ht' : ((n-w : ℕ) : ℤ) = (h : ℤ)*a + (levStep P a : ℤ)*t := by
    rw [Nat.cast_sub hwn]
    omega
  have hsub := lev_finite_subset_forces_semigroup_mem S P hP ha hb hab hPS hp t ht' hh htI
  have hsum := S.add_mem hw hsub
  rwa [show w+(n-w)=n by omega] at hsum

/-- A direct physical exclusion rule for the cap proofs: if w is already in
the semigroup, the central h-fold band after shifting by w is covered on
its correct residue class. The endpoints below use the actual min and max
of the input set, not a rounded normalized interval. -/
theorem lev_physical_band_forces_semigroup_mem
    (S : AddSubmonoid ℕ) (P : Finset ℕ) {a b h n w : ℕ}
    (hP : P ⊆ Finset.Icc a b) (ha : a ∈ P) (hb : b ∈ P) (hab : a < b)
    (hPS : ∀ x ∈ P, x ∈ S) (hp : 3 ≤ P.card) (hw : w ∈ S) (hwn : w ≤ n)
    (hh : 2 * (((b-a)/levStep P a - 1)/(P.card - 2)) ≤ h)
    (hcong : (levStep P a : ℤ) ∣ (n : ℤ)-(w : ℤ)-(h : ℤ)*a)
    (hband : (n : ℤ) ∈ Finset.Icc
      ((w : ℤ)+(h : ℤ)*a+(levStep P a : ℤ)*levLeftOffset P a b)
      ((w : ℤ)+(h : ℤ)*b-(levStep P a : ℤ)*levLeftOffset P a b)) :
    n ∈ S := by
  let g := levStep P a
  let l := (b-a)/g
  let C := levLeftOffset P a b
  obtain ⟨hg, _, _, _, _, _, _, _⟩ := lev_normalize_finite P hP ha hb hab
  have hgZ : 0 < (g : ℤ) := by dsimp only [g]; exact_mod_cast hg
  have hgspan : g*l = b-a := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
  have hspan : (g : ℤ)*(l : ℤ) = (b : ℤ)-(a : ℤ) := by
    rw [← Nat.cast_mul, hgspan, Nat.cast_sub hab.le]
  obtain ⟨t, ht⟩ := hcong
  have heq : (n : ℤ) = (w : ℤ)+(h : ℤ)*a+(g : ℤ)*t := by
    change (n : ℤ)-(w : ℤ)-(h : ℤ)*a = (g : ℤ)*t at ht
    omega
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hband
  change (w : ℤ)+(h : ℤ)*a+(g : ℤ)*C ≤ (n : ℤ) at hlo
  change (n : ℤ) ≤ (w : ℤ)+(h : ℤ)*b-(g : ℤ)*C at hhi
  have hTlo : C ≤ t := (mul_le_mul_iff_of_pos_left hgZ).mp (by omega)
  have hThi : t ≤ (h : ℤ)*l-C := (mul_le_mul_iff_of_pos_left hgZ).mp (calc
    (g : ℤ)*t ≤ (h : ℤ)*b - (h : ℤ)*a - (g : ℤ)*C := by omega
    _ = (h : ℤ)*((b : ℤ)-(a : ℤ)) - (g : ℤ)*C := by ring
    _ = (g : ℤ)*((h : ℤ)*l-C) := by rw [← hspan]; ring)
  exact lev_finite_subset_forces_semigroup_mem_with_shift S P hP ha hb hab hPS hp hw hwn t heq hh
    (Finset.mem_Icc.mpr ⟨hTlo,hThi⟩)

end JSP000299
