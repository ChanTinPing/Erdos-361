import JSP000299.Reduction
import JSP000299.CapArithmetic

namespace JSP000299

/-- The strict open interval (n/(k+1), n/k), expressed using natural
arithmetic without replacing either strict endpoint with a floor inequality. -/
def OpenGenerators (n k : ℕ) : Set ℕ :=
  {x | 0 < x ∧ n < (k + 1) * x ∧ k * x < n}

/-- Repetitions of the generators are allowed in the additive closure. -/
def intervalMonoid (n k : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (OpenGenerators n k)

theorem intervalMonoid_mem_iff_list {n k x : ℕ} :
    x ∈ intervalMonoid n k ↔
      ∃ xs : List ℕ, (∀ y ∈ xs, y ∈ OpenGenerators n k) ∧ xs.sum = x := by
  constructor
  · intro hx
    change x ∈ AddSubmonoid.closure (OpenGenerators n k) at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact ⟨[y], by simpa, by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add y z _ _ ihy ihz =>
        obtain ⟨ys, hys, hy⟩ := ihy
        obtain ⟨zs, hzs, hz⟩ := ihz
        exact ⟨ys ++ zs, by
          intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact hys a h
          · exact hzs a h, by simp [List.sum_append, hy, hz]⟩
  · rintro ⟨xs, hs, rfl⟩
    induction xs with
    | nil => exact (intervalMonoid n k).zero_mem
    | cons y ys ih =>
        exact (intervalMonoid n k).add_mem
          (AddSubmonoid.subset_closure (hs y (by simp)))
          (ih (fun z hz => hs z (by simp [hz])))

private theorem list_scaled_between {n k : ℕ} (xs : List ℕ)
    (hs : ∀ y ∈ xs, y ∈ OpenGenerators n k) :
    k * xs.sum ≤ xs.length * n ∧ xs.length * n ≤ (k + 1) * xs.sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      have hy := hs y (by simp)
      have ht := ih (fun z hz => hs z (by simp [hz]))
      change 0 < y ∧ n < (k + 1) * y ∧ k * y < n at hy
      rw [List.length_cons, List.sum_cons, Nat.succ_mul ys.length n,
        Nat.mul_add k y ys.sum, Nat.mul_add (k + 1) y ys.sum]
      omega

/-- No list, even with repeated terms, can sum to the target. -/
theorem list_sum_ne_target_of_openGenerators {n k : ℕ} (hn : 0 < n) (xs : List ℕ)
    (hs : ∀ y ∈ xs, y ∈ OpenGenerators n k) : xs.sum ≠ n := by
  cases xs with
  | nil => simpa using (ne_of_gt hn).symm
  | cons y ys =>
      have hy := hs y (by simp)
      have ht := list_scaled_between ys (fun z hz => hs z (by simp [hz]))
      change 0 < y ∧ n < (k + 1) * y ∧ k * y < n at hy
      intro h
      simp only [List.sum_cons] at h
      by_cases hlen : ys.length + 1 ≤ k
      · have h1 : k * (y + ys.sum) < (ys.length + 1) * n := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          omega
        rw [h] at h1
        exact (Nat.not_lt.mpr (Nat.mul_le_mul_right n hlen)) h1
      · have h1 : (ys.length + 1) * n < (k + 1) * (y + ys.sum) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
          omega
        rw [h] at h1
        exact (Nat.not_lt.mpr (Nat.mul_le_mul_right n (by omega))) h1

theorem target_not_mem_intervalMonoid {n k : ℕ} (hn : 0 < n) :
    n ∉ intervalMonoid n k := by
  intro h
  obtain ⟨xs, hs, hsum⟩ := intervalMonoid_mem_iff_list.mp h
  exact list_sum_ne_target_of_openGenerators hn xs hs hsum

/-- An integer inside the scaled closed band is a sum of exactly j
elements of the original closed integer interval. -/
theorem exists_list_of_mul_bounds {lo hi : ℕ} (hlohi : lo ≤ hi) (j : ℕ)
    {t : ℕ} (hlo : j * lo ≤ t) (hhi : t ≤ j * hi) :
    ∃ xs : List ℕ,
      xs.length = j ∧ (∀ y ∈ xs, lo ≤ y ∧ y ≤ hi) ∧ xs.sum = t := by
  induction j generalizing t with
  | zero =>
      simp only [Nat.zero_mul] at hhi
      have ht : t = 0 := by omega
      subst t
      exact ⟨[], by simp⟩
  | succ j ih =>
      rw [Nat.succ_mul] at hlo hhi
      let y := min hi (t - j * lo)
      have hylo : lo ≤ y := le_min hlohi (by omega)
      have hyhi : y ≤ hi := min_le_left _ _
      have hyt : y ≤ t - j * lo := min_le_right _ _
      have hrestlo : j * lo ≤ t - y := by omega
      have hresthi : t - y ≤ j * hi := by
        change t - min hi (t - j * lo) ≤ j * hi
        by_cases h : hi ≤ t - j * lo
        · rw [min_eq_left h]
          omega
        · rw [min_eq_right (by omega)]
          have := Nat.mul_le_mul_left j hlohi
          omega
      obtain ⟨ys, hlen, hmem, hsum⟩ := ih hrestlo hresthi
      refine ⟨y :: ys, by simp [hlen], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hylo, hyhi⟩
        · exact hmem z hz
      · rw [List.sum_cons, hsum]
        omega

theorem list_sum_between_mul {lo hi : ℕ} (xs : List ℕ)
    (hs : ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi) :
    xs.length * lo ≤ xs.sum ∧ xs.sum ≤ xs.length * hi := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      have hy := hs y (by simp)
      have ht := ih (fun z hz => hs z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The j-fold integer sumset is exactly the corresponding scaled
integer interval, not merely contained in its real convex hull. -/
theorem mem_repeated_integer_band {lo hi j t : ℕ} (hlohi : lo ≤ hi) :
    (∃ xs : List ℕ,
      xs.length = j ∧ (∀ y ∈ xs, lo ≤ y ∧ y ≤ hi) ∧ xs.sum = t) ↔
      j * lo ≤ t ∧ t ≤ j * hi := by
  constructor
  · rintro ⟨xs, hlen, hs, hsum⟩
    simpa only [hlen, hsum] using list_sum_between_mul xs hs
  · rintro ⟨hlo, hhi⟩
    exact exists_list_of_mul_bounds hlohi j hlo hhi

theorem mem_openGenerators_iff_bounds {n k x : ℕ} (hn : 0 < n) (hk : 0 < k) :
    x ∈ OpenGenerators n k ↔ n / (k + 1) + 1 ≤ x ∧ x ≤ (n - 1) / k := by
  constructor
  · rintro ⟨_, hlo, hhi⟩
    rw [Nat.mul_comm (k + 1)] at hlo
    rw [Nat.mul_comm k] at hhi
    have hs := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr hlo
    exact ⟨hs, (Nat.le_div_iff_mul_le hk).mpr (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨lt_of_lt_of_le (Nat.zero_lt_succ _) hlo, ?_, ?_⟩
    · rw [Nat.mul_comm (k + 1)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp hlo
    · rw [Nat.mul_comm k]
      have := (Nat.le_div_iff_mul_le hk).mp hhi
      omega

theorem mem_intervalMonoid_of_band {n k j t : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hgen : n / (k + 1) + 1 ≤ (n - 1) / k)
    (hlo : j * (n / (k + 1) + 1) ≤ t) (hhi : t ≤ j * ((n - 1) / k)) :
    t ∈ intervalMonoid n k := by
  obtain ⟨xs, _, hmem, hsum⟩ := exists_list_of_mul_bounds hgen j hlo hhi
  exact intervalMonoid_mem_iff_list.mpr
    ⟨xs, fun y hy => (mem_openGenerators_iff_bounds hn hk).mpr (hmem y hy), hsum⟩

/-- The three complete bands with generator parameter 7 give a uniform
finite lower bound at the last interior crossing. -/
theorem extremum_lower_at_37_84 (n : ℕ) :
    3 * n ≤ 28 * extremum (37 * n / 84) n + 252 := by
  by_cases hnsmall : n ≤ 84
  · omega
  let L := n / 8 + 1
  let U := (n - 1) / 7
  have hn : 0 < n := by omega
  have hLU : L ≤ U := by
    dsimp [L, U]
    omega
  let A : Finset ℕ := Finset.Icc L U
  let B : Finset ℕ := Finset.Icc (2 * L) (2 * U)
  let C : Finset ℕ := Finset.Icc (3 * L) (3 * U)
  have hL : 1 ≤ L := by simp [L]
  have hsep1 : U < 2 * L := by dsimp [L, U]; omega
  have hsep2 : 2 * U < 3 * L := by dsimp [L, U]; omega
  have hcap : 3 * U ≤ 37 * n / 84 := by dsimp [U]; omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (Finset.mem_Icc.mp hx).2
    have h2 := (Finset.mem_Icc.mp hy).1
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro x hx hz
    have h3 := (Finset.mem_Icc.mp hz).1
    rcases Finset.mem_union.mp hx with hx | hx
    · have h1 := (Finset.mem_Icc.mp hx).2
      omega
    · have h2 := (Finset.mem_Icc.mp hx).2
      omega
  let S := intervalMonoid n 7
  have hS : n ∉ S := target_not_mem_intervalMonoid hn
  have hABCS : ∀ x ∈ (A ∪ B) ∪ C, x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · have hi := Finset.mem_Icc.mp hx
        exact mem_intervalMonoid_of_band hn (by decide : 0 < 7) (by exact hLU)
          (j := 1) (by simpa only [Nat.one_mul] using hi.1) (by simpa only [Nat.one_mul] using hi.2)
      · have hi := Finset.mem_Icc.mp hx
        exact mem_intervalMonoid_of_band hn (by decide : 0 < 7) (by exact hLU)
          (j := 2) hi.1 hi.2
    · have hi := Finset.mem_Icc.mp hx
      exact mem_intervalMonoid_of_band hn (by decide : 0 < 7) (by exact hLU)
        (j := 3) hi.1 hi.2
  have hABCcap : (A ∪ B) ∪ C ⊆ Finset.Icc 1 (37 * n / 84) := by
    intro x hx
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · have h := Finset.mem_Icc.mp hx
        omega
      · have h := Finset.mem_Icc.mp hx
        omega
    · have h := Finset.mem_Icc.mp hx
      omega
  have havoid := avoids_of_subset_submonoid n S hS ((A ∪ B) ∪ C) hABCS
  have hcard := extremum_ge_card ((A ∪ B) ∪ C) hABCcap havoid
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at hcard
  simp only [A, B, C, Nat.card_Icc] at hcard
  have hUL : n ≤ 56 * (U - L) + 112 := by dsimp [U, L]; omega
  omega


/-- The integer construction in the exact real-cap convention of the
original problem, with an explicit loss of at most 9/n. -/
theorem density_lower_at_37_84 {n : ℕ} (hn : 0 < n) :
    (3 : ℝ) / 28 - 9 / (n : ℝ) ≤ density (37 / 84) n := by
  have hcap : ⌊(37 / 84 : ℝ) * (n : ℝ)⌋₊ = 37 * n / 84 := by
    have hmul : (37 : ℝ) * (n : ℝ) = ((37 * n : ℕ) : ℝ) := by norm_num
    rw [div_mul_eq_mul_div, hmul]
    exact Nat.floor_div_eq_div (K := ℝ) (37 * n) 84
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h : (3 : ℝ) * (n : ℝ) ≤ 28 * (extremum (37 * n / 84) n : ℝ) + 252 := by
    exact_mod_cast extremum_lower_at_37_84 n
  rw [density, Erdos361.Statement.Fc, hcap]
  apply (le_div_iff₀ hnR).2
  rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
  linarith

open Filter in
theorem eventually_density_lower_at_37_84 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ) / 28 - ε ≤ density (37 / 84) n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (9 / ε)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNn := hN.trans_le hnR
  have hpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hNn
  have hn0 : 0 < n := by exact_mod_cast hpos
  have hεn : (9 : ℝ) / (n : ℝ) < ε := by
    apply (div_lt_iff₀ hpos).2
    simpa [mul_comm] using (div_lt_iff₀ hε).1 hNn
  exact (by linarith : (3 : ℝ) / 28 - ε ≤ 3 / 28 - 9 / (n : ℝ)).trans
    (density_lower_at_37_84 hn0)

end JSP000299
