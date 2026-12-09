/-
MIT-licensed portions of Mateo Matijasevick's Erdős #361 Lean development,
pinned at 27f45e7f84894993c1471e952608319aebc53eee.
Source: Erdos361/Core.lean (two small avoider lemmas and the last section)
and Erdos361/Asymptotics.lean (the regular range).
Changes: use a local namespace and the shared Statement import, and refer
to the extracted finite theorem directly. Mathematical scope is unchanged.
See vendor/LICENSE-Matijasevick-MIT.
-/
import Erdos361.Statement

set_option autoImplicit false
open Finset Filter Topology
open scoped Classical

namespace JSP000299.UpstreamLargeCap
open Erdos361.Statement

lemma Avoids.subset {A B : Finset ℕ} {n : ℕ} (hav : Avoids A n) (h : B ⊆ A) : Avoids B n :=
  fun C hC => hav C (hC.trans h)

lemma no_pair {A : Finset ℕ} {n x y : ℕ} (hav : Avoids A n)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hsum : x + y = n) : False := by
  have hsub : ({x, y} : Finset ℕ) ⊆ A := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with h | h <;> subst h <;> assumption
  have hs : ({x, y} : Finset ℕ).sum id = n := by
    rw [Finset.sum_pair hne]; simpa using hsum
  have := hav {x, y} hsub hs
  have : x ∈ (∅ : Finset ℕ) := this ▸ (by simp)
  simpa using this

def extremal (M n : ℕ) : Finset ℕ := Icc ((n + 1) / 2) (n - 1) ∪ Icc (n + 1) M

/-- `n ∉ A` for any avoider (the singleton `{n}` sums to `n`). -/
lemma not_mem_of_avoids {A : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hav : Avoids A n) : n ∉ A := by
  intro hmem
  have hsub : ({n} : Finset ℕ) ⊆ A := by simpa using hmem
  have h0 : ({n} : Finset ℕ).sum id = n := by simp
  have := hav {n} hsub h0
  simpa using this

lemma low_card_le {A : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hav : Avoids A n)
    (hlow : A ⊆ Icc 1 (n - 1)) : A.card ≤ n / 2 := by
  have hmap : ∀ x ∈ A, min x (n - x) ∈ Icc 1 (n / 2) := by
    intro x hx
    have hx' := hlow hx
    rw [mem_Icc] at hx'
    obtain ⟨hx1, hx2⟩ := hx'
    rw [mem_Icc]
    constructor
    · -- 1 ≤ min x (n-x)
      have : 1 ≤ n - x := by omega
      omega
    · -- min x (n-x) ≤ n/2
      omega
  have hinj : Set.InjOn (fun x => min x (n - x)) A := by
    intro x hx y hy hxy
    simp only at hxy
    have hxL := hlow hx; have hyL := hlow hy
    rw [mem_Icc] at hxL hyL
    by_contra hne
    -- min x (n-x) = min y (n-y) with x ≠ y forces x + y = n
    have hsum : x + y = n := by omega
    exact no_pair hav hx hy hne hsum
  calc A.card ≤ (Icc 1 (n / 2)).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = n / 2 := by rw [Nat.card_Icc]; omega

/-- **The upper bound.** Every avoider `A ⊆ [1,M]` of `n` has `|A| ≤ M − ⌈n/2⌉`. -/
theorem avoider_card_le {A : Finset ℕ} {M n : ℕ} (hn : 1 ≤ n) (hM : n ≤ M)
    (hsub : A ⊆ Icc 1 M) (hav : Avoids A n) : A.card ≤ M - (n + 1) / 2 := by
  -- split A = (A ∩ [1,n-1]) ∪ (A ∩ [n+1,M]); n ∉ A
  set Alo := A ∩ Icc 1 (n - 1) with hAlo
  set Ahi := A ∩ Icc (n + 1) M with hAhi
  have hnotn := not_mem_of_avoids hn hav
  have hpart : A = Alo ∪ Ahi := by
    apply Finset.ext; intro a
    simp only [hAlo, hAhi, mem_union, mem_inter, mem_Icc]
    constructor
    · intro ha
      have := hsub ha; rw [mem_Icc] at this
      rcases lt_trichotomy a n with h | h | h
      · exact Or.inl ⟨ha, this.1, by omega⟩
      · exact absurd (h ▸ ha) hnotn
      · exact Or.inr ⟨ha, by omega, this.2⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint Alo Ahi := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [hAlo, hAhi, mem_inter, mem_Icc] at ha hb
    omega
  have hcard : A.card = Alo.card + Ahi.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hlo : Alo.card ≤ n / 2 := by
    have hsubA : Alo ⊆ A := by intro a ha; simp only [hAlo, mem_inter] at ha; exact ha.1
    apply low_card_le hn (Avoids.subset hav hsubA)
    intro a ha; simp only [hAlo, mem_inter] at ha; exact ha.2
  have hhi : Ahi.card ≤ M - n := by
    calc Ahi.card ≤ (Icc (n + 1) M).card := by
            apply Finset.card_le_card; intro a ha
            simp only [hAhi, mem_inter] at ha; exact ha.2
      _ = M - n := by rw [Nat.card_Icc]; omega
  omega

/-! ### Lower bound: the extremal construction -/

lemma extremal_subset {M n : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) : extremal M n ⊆ Icc 1 M := by
  intro a ha
  simp only [extremal, mem_union, mem_Icc] at ha
  rw [mem_Icc]
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma extremal_avoids {M n : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) : Avoids (extremal M n) n := by
  intro B hB hsum
  by_contra hBne
  replace hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBne
  -- every element of B is ≥ ⌈n/2⌉; if two or more, sum > n; if one, < n unless it is ... but all < n or > n
  have hmem : ∀ b ∈ B, (n + 1) / 2 ≤ b := by
    intro b hb
    have := hB hb
    simp only [extremal, mem_union, mem_Icc] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hne_n : ∀ b ∈ B, b ≠ n := by
    intro b hb hbn
    have := hB hb
    simp only [extremal, mem_union, mem_Icc] at this
    omega
  obtain ⟨b0, hb0⟩ := hBne
  rcases eq_or_lt_of_le (Finset.one_le_card.mpr ⟨b0, hb0⟩) with h1 | h2
  · -- |B| = 1: B = {b0}, sum = b0, but b0 ≠ n and b0 ... sum = n means b0 = n, contra
    have : B = {b0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hb0, ?_⟩; intro x hx
      have := Finset.card_le_one.mp (le_of_eq h1.symm) x hx b0 hb0
      exact this
    rw [this] at hsum; simp at hsum
    exact hne_n b0 hb0 hsum
  · -- |B| ≥ 2: pick two distinct, both ≥ (n+1)/2, sum ≥ n+1 > n but total sum = n
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp h2
    have hb1v := hmem b1 hb1
    have hb2v := hmem b2 hb2
    have hpair : ({b1, b2} : Finset ℕ) ⊆ B := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with h | h <;> subst h <;> assumption
    have hle : b1 + b2 ≤ ∑ x ∈ B, x := by
      have h : ∑ x ∈ ({b1, b2} : Finset ℕ), x ≤ ∑ x ∈ B, x :=
        Finset.sum_le_sum_of_subset hpair
      rwa [Finset.sum_pair hb12] at h
    have hsum' : (∑ x ∈ B, x) = n := hsum
    -- b1,b2 ≥ ⌈n/2⌉ and distinct ⟹ b1+b2 > n (odd) or = n only if equal (even, excluded)
    omega

lemma extremal_card {M n : ℕ} (hn : 1 ≤ n) (hM : n ≤ M) :
    (extremal M n).card = M - (n + 1) / 2 := by
  have hdisj : Disjoint (Icc ((n + 1) / 2) (n - 1)) (Icc (n + 1) M) := by
    rw [Finset.disjoint_left]; intro a ha hb
    rw [mem_Icc] at ha hb; omega
  rw [extremal, Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]
  omega

/-! ### Assemble F -/

theorem erdos361_cge1 (M n : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) :
    F M n = M - (n + 1) / 2 := by
  apply le_antisymm
  · -- F ≤ M - ⌈n/2⌉: every avoider bounded
    rw [F, Finset.sup_le_iff]
    intro A hA
    simp only [Avoiders, mem_filter, mem_powerset] at hA
    exact avoider_card_le hn hM hA.1 hA.2
  · -- F ≥ M - ⌈n/2⌉: extremal achieves it
    rw [F]
    have hmem : extremal M n ∈ Avoiders M n := by
      simp only [Avoiders, mem_filter, mem_powerset]
      exact ⟨extremal_subset hn hM, extremal_avoids hn hM⟩
    calc M - (n + 1) / 2 = (extremal M n).card := (extremal_card hn hM).symm
      _ ≤ (Avoiders M n).sup Finset.card := Finset.le_sup hmem




/-- Pointwise bounds in the regular range `c ≥ 1`. -/
lemma Fc_bounds_cge1 (c : ℝ) (hc : 1 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    (c - 1 / 2) - (3 / 2) * (1 / (n : ℝ)) ≤ (Fc c n : ℝ) / n ∧
      (Fc c n : ℝ) / n ≤ c - 1 / 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) < c := by linarith
  have hcn0 : (0 : ℝ) ≤ c * n := by positivity
  set M : ℕ := ⌊c * (n : ℝ)⌋₊ with hM
  have hnM : n ≤ M := by
    rw [hM]
    apply Nat.le_floor
    have h1 : 1 * (n : ℝ) ≤ c * n := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
    linarith
  have hF : Fc c n = M - (n + 1) / 2 := by
    rw [Fc, ← hM]; exact erdos361_cge1 M n hn hnM
  have hle : (n + 1) / 2 ≤ M := by omega
  have hFR : (Fc c n : ℝ) = (M : ℝ) - (((n + 1) / 2 : ℕ) : ℝ) := by
    rw [hF, Nat.cast_sub hle]
  have hMle : (M : ℝ) ≤ c * n := by rw [hM]; exact Nat.floor_le hcn0
  have hMgt : c * n - 1 < (M : ℝ) := by rw [hM]; exact Nat.sub_one_lt_floor _
  have hh1 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * ((n + 1) / 2) := by omega
    exact_mod_cast h1
  have hh2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    exact_mod_cast h1
  constructor
  · rw [le_div_iff₀ hnpos]
    have h1n : (1 / (n : ℝ)) * n = 1 := by rw [one_div]; exact inv_mul_cancel₀ hnpos.ne'
    have hexp : ((c - 1 / 2) - (3 / 2) * (1 / (n : ℝ))) * n = (c - 1 / 2) * n - 3 / 2 := by
      rw [sub_mul, mul_assoc, h1n, mul_one]
    rw [hexp, hFR]
    linarith
  · rw [div_le_iff₀ hnpos, hFR]
    linarith

/-- **Regular range:** for `c ≥ 1`, `f_c(n)/n → c - 1/2`. -/
theorem Fc_limit_cge1 (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ => (Fc c n : ℝ) / n) atTop (𝓝 (c - 1 / 2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => (c - 1 / 2) - (3 / 2) * (1 / (n : ℝ))) (h := fun _ : ℕ => c - 1 / 2)
  · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := c - 1 / 2)).sub (h1.const_mul (3 / 2))
    simpa using h2
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Fc_bounds_cge1 c hc n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Fc_bounds_cge1 c hc n hn).2


end JSP000299.UpstreamLargeCap
