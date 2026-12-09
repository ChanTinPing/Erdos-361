import JSP000299.LevSemigroup

open scoped Pointwise

namespace JSP000299

/-- GCD of the offsets from the actual left endpoint. -/
def levStep (P : Finset ℕ) (a : ℕ) : ℕ := P.gcd (· - a)

/-- Translate to zero and divide all offsets by their common step. -/
def levNormalized (P : Finset ℕ) (a : ℕ) : Finset ℕ :=
  P.image (fun x => (x-a) / levStep P a)

theorem lev_normalize_finite (P : Finset ℕ) {a b : ℕ}
    (hP : P ⊆ Finset.Icc a b) (ha : a ∈ P) (hb : b ∈ P) (hab : a < b) :
    let g := levStep P a
    let A := levNormalized P a
    let l := (b-a)/g
    0 < g ∧ 0 < l ∧ A.card = P.card ∧ A ⊆ Finset.Icc 0 l ∧
      0 ∈ A ∧ l ∈ A ∧ A.gcd id = 1 ∧ A.image (fun x => a+g*x) = P := by
  classical
  dsimp only
  let g := levStep P a
  let A := levNormalized P a
  let l := (b-a)/g
  have hgd (x : ℕ) (hx : x ∈ P) : g ∣ x-a := Finset.gcd_dvd hx
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hgd b hb) (by omega)
  have hrecover (x : ℕ) (hx : x ∈ P) : g*((x-a)/g) = x-a := Nat.mul_div_cancel' (hgd x hx)
  have hgl : g*l=b-a := hrecover b hb
  have hl : 0 < l := Nat.pos_of_ne_zero (fun e => by
    rw [e, Nat.mul_zero] at hgl
    omega)
  have hcard : A.card = P.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxl := (Finset.mem_Icc.mp (hP hx)).1
    have hyl := (Finset.mem_Icc.mp (hP hy)).1
    have h := congrArg (g * ·) hxy
    change g*((x-a)/g) = g*((y-a)/g) at h
    rw [hrecover x hx, hrecover y hy] at h
    omega
  have hnorm : A ⊆ Finset.Icc 0 l := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hUb := (Finset.mem_Icc.mp (hP hu)).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
  have h0 : 0 ∈ A := Finset.mem_image.mpr ⟨a, ha, by simp⟩
  have hend : l ∈ A := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hgcd : A.gcd id = 1 := by
    have hgcd' : g = g * A.gcd id := calc
      g = P.gcd (fun x => g*((x-a)/g)) := Finset.gcd_congr rfl (fun x hx => (hrecover x hx).symm)
      _ = A.gcd (fun x => g * id x) := by rw [show A = P.image (fun x => (x-a)/g) by rfl, Finset.gcd_image]; rfl
      _ = g * A.gcd id := by rw [Finset.gcd_mul_left]; simp
    apply Nat.mul_left_cancel hg
    simpa using hgcd'.symm
  have himage : A.image (fun x => a+g*x) = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hz' := (Finset.mem_Icc.mp (hP hz)).1
      have heq : a + g*((z-a)/g) = z := by rw [hrecover z hz]; omega
      exact heq.symm ▸ hz
    · intro hx
      have hx' := (Finset.mem_Icc.mp (hP hx)).1
      have heq : a + g*((x-a)/g) = x := by rw [hrecover x hx]; omega
      exact Finset.mem_image.mpr ⟨(x-a)/g, Finset.mem_image.mpr ⟨x,hx,rfl⟩, heq⟩
  exact ⟨hg, hl, hcard, hnorm, h0, hend, hgcd, himage⟩

/-- Formula with the canonical floor value of κ. Cardinality at least three
makes the denominator positive. -/
theorem levCanonicalKappa_pos_and_bounds {p l : ℕ} (hp : 3 ≤ p) (hcap : p ≤ l+1) :
    let κ := (l-1)/(p-2)
    1 ≤ κ ∧ κ*(p-2)+1 ≤ l ∧ l ≤ (κ+1)*(p-2)+1 := by
  dsimp only
  have hd : 0 < p-2 := by omega
  have h₁ : 1 ≤ (l-1)/(p-2) := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have h₂ := Nat.div_mul_le_self (l-1) (p-2)
  have h₃ := Nat.lt_mul_div_succ (l-1) hd
  rw [Nat.mul_comm] at h₃
  exact ⟨h₁, by omega, by omega⟩

/-- Exact shifted Lev membership in the genuine additive semigroup, taking
the real finite subset as input. There is no unproved normalization premise. -/
theorem lev_finite_subset_forces_semigroup_mem (S : AddSubmonoid ℕ) (P : Finset ℕ)
    {a b h n : ℕ} (hP : P ⊆ Finset.Icc a b) (ha : a ∈ P) (hb : b ∈ P) (hab : a < b)
    (hPS : ∀ x ∈ P, x ∈ S) (hp : 3 ≤ P.card)
    (t : ℤ) (ht : (n : ℤ) = (h : ℤ)*a + (levStep P a : ℤ)*t)
    (hh : 2 * (((b-a)/levStep P a - 1)/(P.card - 2)) ≤ h)
    (htI : let l := (b-a)/levStep P a
      let κ := (l-1)/(P.card-2)
      let C : ℤ := (κ : ℤ) * (2*(l : ℤ) - ((κ : ℤ)+1)*((P.card-2 : ℕ) : ℤ) - 2)
      t ∈ Finset.Icc C ((h : ℤ)*l-C)) :
    n ∈ S := by
  let g := levStep P a
  let A := levNormalized P a
  let l := (b-a)/g
  obtain ⟨_, hl, hcard, hnorm, h0, hL, hgcd, him⟩ := lev_normalize_finite P hP ha hb hab
  change A.card = P.card at hcard
  have hcp : A.card ≤ l+1 := by
    have hc := Finset.card_le_card hnorm
    simpa [Nat.card_Icc] using hc
  obtain ⟨hk0, hklo, hkhi⟩ := levCanonicalKappa_pos_and_bounds (p:=A.card) (l:=l)
    (by rw [hcard]; exact hp) hcp
  rw [← hcard] at hh htI
  exact lev_interval_forces_semigroup_mem S A hl hnorm h0 hL hgcd hk0 hklo hkhi hh
    (fun x hx => hPS (a+g*x) (him ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩)) t ht htI

end JSP000299
