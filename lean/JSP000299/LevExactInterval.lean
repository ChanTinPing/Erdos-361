import JSP000299.LevGrowth
import JSP000299.LevIntervalCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Pointwise

namespace JSP000299

theorem addFolds_add {G : Type*} [AddMonoid G] [DecidableEq G]
    (A : Finset G) (u v : ℕ) : addFolds A (u + v) = addFolds A u + addFolds A v := by
  induction u with
  | zero => simp [Finset.singleton_zero]
  | succ u ih => rw [Nat.succ_add, addFolds_succ, addFolds_succ, ih, add_assoc]

theorem addFolds_subset_Icc {A : Finset ℕ} {l : ℕ} (hA : A ⊆ Finset.Icc 0 l) (k : ℕ) :
    addFolds A k ⊆ Finset.Icc 0 (k * l) := by
  induction k with
  | zero => simp
  | succ k ih =>
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      have huL := (Finset.mem_Icc.mp (hA hu)).2
      have hvL := (Finset.mem_Icc.mp (ih hv)).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [Nat.succ_mul]; omega⟩

private theorem lev_small_fold_cardinality (A : Finset ℕ) {l : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A) (hgcd : A.gcd id = 1)
    {κ : ℕ} (hκ : κ * (A.card - 2) + 1 ≤ l) :
    ∀ j : ℕ, j ≤ κ →
      j * (j + 1) * (A.card - 2) + 2 * j + 2 ≤ 2 * (addFolds A j).card := by
  let d := A.card - 2
  change κ * d + 1 ≤ l at hκ
  change ∀ j : ℕ, j ≤ κ → j * (j + 1) * d + 2 * j + 2 ≤ 2 * (addFolds A j).card
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      intro hj
      have hmul := Nat.mul_le_mul_right d hj
      have hmin : min l ((j + 1) * d + 1) = (j + 1) * d + 1 := min_eq_right (by omega)
      have hgrow := lev_normalized_addFolds_growth A hl0 hA h0 hl hgcd j
      change (addFolds A j).card + min l ((j+1) * d + 1) ≤ _ at hgrow
      have hgrow' : (addFolds A j).card + ((j+1)*d+1) ≤ (addFolds A (j+1)).card := by
        simpa only [hmin] using hgrow
      clear hgrow hmin
      have hbase := ih (by omega)
      calc
        (j+1) * (j+1+1) * d + 2*(j+1)+2 =
            j*(j+1)*d + 2*j+2 + 2*((j+1)*d+1) := by ring
        _ ≤ 2 * (addFolds A (j+1)).card := by omega

/-- Lev's sharp interval, including the h = 2κ endpoint. For a normalized
gcd-one set A, let κ fulfill κ(|A|−2)+1 ≤ l ≤ (κ+1)(|A|−2)+1.
The exact excluded width on each side is κ(2l−(κ+1)(|A|−2)−2).
Either admissible κ is allowed when the upper/lower thresholds coincide. -/
theorem lev_normalized_exact_interval (A : Finset ℕ) {l κ : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A) (hgcd : A.gcd id = 1)
    (hκ0 : 1 ≤ κ) (hκlo : κ * (A.card - 2) + 1 ≤ l)
    (hκhi : l ≤ (κ + 1) * (A.card - 2) + 1)
    (h : ℕ) (hh : 2 * κ ≤ h) :
    let C : ℤ := (κ : ℤ) * (2 * (l : ℤ) - ((κ : ℤ) + 1) * ((A.card - 2 : ℕ) : ℤ) - 2)
    Finset.Icc C ((h : ℤ) * l - C) ⊆ addFolds (A.image (fun x : ℕ => (x : ℤ))) h := by
  classical
  dsimp
  let B := A.image (fun x : ℕ => (x : ℤ))
  let L : ℤ := l
  let K : ℤ := κ
  let d : ℤ := (A.card - 2 : ℕ)
  let R := (K + 1) * d + 2 - L
  let C := K * (L - R)
  have hR : 1 ≤ R := by
    have hv : L ≤ (K + 1)*d + 1 := by dsimp only [L, K, d]; exact_mod_cast hκhi
    dsimp [R]
    omega
  have hK : 1 ≤ K := by dsimp only [K]; exact_mod_cast hκ0
  have hL : 0 ≤ L := by dsimp only [L]; exact_mod_cast (Nat.zero_le l)
  have hKR : 1 ≤ K * R := by
    simpa using mul_le_mul hK hR (show (0 : ℤ) ≤ 1 by decide) (show 0 ≤ K by omega)
  have hKL : 0 ≤ K * L := mul_nonneg (by omega) hL
  have hbound (j : ℕ) : addFolds B j ⊆ Finset.Icc 0 ((j : ℤ) * L) := by
    rw [← cast_image_addFolds]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hu' := Finset.mem_Icc.mp (addFolds_subset_Icc hA j hu)
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [L]; exact_mod_cast hu'.2⟩
  have hcard (j : ℕ) : (addFolds B j).card = (addFolds A j).card := by
    rw [← cast_image_addFolds]
    exact Finset.card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x : ℤ))
      from Int.ofNat_injective)
  have hs : K * (K + 1) * d + 2 * K + 2 ≤ 2 * ((addFolds B κ).card : ℤ) := by
    rw [hcard]
    dsimp only [K, d]
    exact_mod_cast lev_small_fold_cardinality A hl0 hA h0 hl hgcd hκlo κ le_rfl
  have hstep : (addFolds B κ).card + l ≤ (addFolds B (κ+1)).card := by
    rw [hcard, hcard]
    simpa only [min_eq_left hκhi] using lev_normalized_addFolds_growth A hl0 hA h0 hl hgcd κ
  have hstepZ : ((addFolds B κ).card : ℤ) + L ≤ ((addFolds B (κ+1)).card : ℤ) := by
    dsimp only [L]
    exact_mod_cast hstep
  have hsum : K * L + K * R + 2 = K * (K + 1) * d + 2 * K + 2 := by
    dsimp only [R]
    ring
  have hbase : Finset.Icc C (((2 * κ : ℕ) : ℤ) * L - C) ⊆ addFolds B (2 * κ) := by
    rw [two_mul κ, addFolds_add]
    have hf := central_interval_of_card_sum (addFolds B κ) (addFolds B κ)
      (K*L) (K*L) (K*L+K*R+2) hKL (hbound κ) (hbound κ) (by omega) (by omega)
    have h₁ : K * L + K * L - (K * L + K * R + 2) + 2 = C := by dsimp only [C]; ring
    have h₂ : K * L + K * R + 2 - 2 = (((κ + κ : ℕ) : ℤ) * L - C) := by
      dsimp only [C, K]
      push_cast
      ring
    simpa only [h₁, h₂] using hf
  have hodd : Finset.Icc C (((2 * κ + 1 : ℕ) : ℤ) * L - C) ⊆ addFolds B (2 * κ + 1) := by
    have heq : 2 * κ + 1 = κ + (κ + 1) := by omega
    rw [heq, addFolds_add]
    have hκcast : ((κ+1 : ℕ) : ℤ) * L = (K+1)*L := by simp [K]
    have hbound' := hbound (κ+1)
    rw [hκcast] at hbound'
    have hspan : max (K*L) ((K+1)*L) + 1 < K*L+K*R+2+L := by
      have hsplit : (K+1)*L = K*L+L := by ring
      rw [hsplit, max_eq_right (by omega)]
      omega
    have hf := central_interval_of_card_sum (addFolds B κ) (addFolds B (κ+1))
      (K*L) ((K+1)*L) (K*L+K*R+2+L) hKL (hbound κ) hbound' (by omega) hspan
    have h₁ : K * L + (K+1) * L - (K * L + K * R + 2 + L) + 2 = C := by
      dsimp only [C]
      ring
    have h₂ : K * L + K * R + 2 + L - 2 = (((κ + (κ + 1) : ℕ) : ℤ) * L - C) := by
      dsimp only [C, K]
      push_cast
      ring
    simpa only [h₁, h₂] using hf
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨0, h0, by simp⟩
  have hBL : L ∈ B := Finset.mem_image.mpr ⟨l, hl, rfl⟩
  have hrest : ∀ j : ℕ,
      Finset.Icc C ((((2 * κ + 1 + j : ℕ) : ℤ)) * L - C) ⊆ addFolds B (2 * κ + 1 + j) := by
    intro j
    induction j with
    | zero => simpa using hodd
    | succ j ih =>
      have hspan : L ≤ (((2 * κ + 1 + j : ℕ) : ℤ) * L - C) - C + 1 := by
        have hj : 0 ≤ (j : ℤ) * L := mul_nonneg (by omega) hL
        have hwidth : (((2 * κ + 1 + j : ℕ) : ℤ) * L - C) - C + 1 =
            L + 2 * (K*R) + (j : ℤ) * L + 1 := by
          dsimp only [C, K]
          push_cast
          ring
        rw [hwidth]
        omega
      have hnext := interval_extend_by_endpoints B (addFolds B (2*κ+1+j)) C
        (((2*κ+1+j : ℕ) : ℤ)*L-C) L hB0 hBL hL hspan ih
      have hidx : 2*κ+1+(j+1) = 2*κ+1+j+1 := by omega
      rw [hidx, addFolds_succ]
      have hright : ((2*κ+1+j+1 : ℕ) : ℤ)*L-C = ((2*κ+1+j : ℕ) : ℤ)*L-C+L := by
        push_cast
        ring
      rwa [hright]
  have hC : (κ : ℤ) * (2 * (l : ℤ) - ((κ : ℤ) + 1) * ((A.card - 2 : ℕ) : ℤ) - 2) = C := by
    dsimp only [C, R, K, L, d]
    ring
  rw [hC]
  by_cases he : h = 2*κ
  · rwa [he]
  · have hei : 2*κ+1+(h-(2*κ+1))=h := by omega
    have hf := hrest (h-(2*κ+1))
    rwa [hei] at hf

end JSP000299
