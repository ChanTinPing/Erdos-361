import JSP000299.ThirdCrossingTable

namespace JSP000299.ThirdCrossing
open Certificates

noncomputable def targetR : ℝ := 55/3
noncomputable def capR : ℝ := 67/12

theorem use_dual {m L : ℕ} (d : NaturalLayerDual m L) (hd : d.Valid targetQ capQ)
    (F : ℝ→ℝ) (a : ℝ) (hA : TrueAperyModulus F targetR a)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a)
    (hz : ∀ t≤a, F t=0) (hl : (d.low:ℝ)≤a) (hh : a≤(d.high:ℝ)) :
    F capR≤1 := by
  have hN : (targetQ:ℝ)=targetR := by norm_num [targetQ,targetR]
  have hC : (capQ:ℝ)=capR := by norm_num [capQ,capR]
  rw [←hN] at hA
  rw [←hC] at hlo hhi ⊢
  exact d.sound targetQ capQ hd F a hA hlo hhi hz hl hh

private theorem balance_low (F : ℝ→ℝ) (a : ℝ) (L : ℕ)
    (hL : 5≤L) (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤5) (hhi : capR≤((L:ℝ)+1)*a) :
    F capR≤1 := by
  apply balanced_budget_le_one F targetR a capR 5 L (by decide) (by omega) ha hz hu
    (hlo.trans (by norm_num [capR])) hhi (by norm_num [capR,targetR]) hlo
  let J := 5*(L-1)/2
  have H : 5≤L → J≥2*L := by dsimp only [J]; omega
  have HL : 5≤L := by omega
  have HR : (J:ℝ)≥2*(L:ℝ) := by exact_mod_cast H HL
  have HH := mul_le_mul_of_nonneg_right HR ha.positive.le
  have HC := hhi
  change capR*5+(L:ℝ)*a ≤ 5+targetR+((J:ℝ)+1)*a
  norm_num [capR,targetR] at HC ⊢
  nlinarith only [HH,HC]

private theorem balance_six (F : ℝ→ℝ) (a : ℝ) (L : ℕ)
    (hL : 5≤L) (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a)
    (hband : 3*capR-targetR/2-3≤((L:ℝ)-1)*a) :
    F capR≤1 := by
  apply balanced_budget_le_one F targetR a capR 6 L (by decide) (by omega) ha hz hu
    hlo hhi (by norm_num [capR,targetR]) (hlo.trans (by norm_num [capR]))
  have he : 6*(L-1)/2=3*(L-1) := by omega
  rw [he,Nat.cast_mul,Nat.cast_sub (show 1≤L by omega),Nat.cast_one,Nat.cast_ofNat]
  push_cast
  nlinarith only [hband]

/-- The ordinary layers of the third crossing, using short affine duals
for L=5,...,10 and uniform balanced truncations outside those bands. -/
theorem ordinary_layers_ge_five (F : ℝ→ℝ) (a : ℝ) (L : ℕ) (hL : 5≤L)
    (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a) : F capR≤1 := by
  by_cases h11 : 11≤L
  · have HL : (10:ℝ)*((L:ℝ)+1)≤12*((L:ℝ)-1) := by
      have H : (11:ℝ)≤(L:ℝ) := by exact_mod_cast h11
      linarith
    have HH := mul_le_mul_of_nonneg_right HL ha.positive.le
    have HC := mul_le_mul_of_nonneg_left hhi (show (0:ℝ)≤10 by norm_num)
    apply balance_six F a L (by omega) ha hz hu hlo hhi
    norm_num [capR,targetR] at HC ⊢
    nlinarith only [HH,HC]
  by_cases hLow : (L:ℝ)*a≤5
  · exact balance_low F a L (by omega) ha hz hu hLow hhi
  have H : L=5 ∨ L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨ L=10 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have hl : 1≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤185/172
    · exact use_dual ordinary5band0 ordinary5band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary5band0]; linarith)
        (by norm_num [ordinary5band0]; exact h0)
    by_cases h1 : a≤67/60
    · exact use_dual ordinary5band1 ordinary5band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary5band1]; linarith)
        (by norm_num [ordinary5band1]; exact h1)
    norm_num [capR] at hlo; linarith only [hlo,h1]
  · have hl : 5/6≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤68/75
    · exact use_dual ordinary6band0 ordinary6band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band0]; linarith)
        (by norm_num [ordinary6band0]; exact h0)
    by_cases h1 : a≤11/12
    · exact use_dual ordinary6band1 ordinary6band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band1]; linarith)
        (by norm_num [ordinary6band1]; exact h1)
    exact balance_six F a 6 (by decide) ha hz hu hlo hhi
      (by norm_num [capR,targetR]; linarith only [h1])
  · have hl : 5/7≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤55/72
    · exact use_dual ordinary7band0 ordinary7band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary7band0]; linarith)
        (by norm_num [ordinary7band0]; exact h0)
    exact balance_six F a 7 (by decide) ha hz hu hlo hhi
      (by norm_num [capR,targetR]; linarith only [h0])
  · have hl : 5/8≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤55/84
    · exact use_dual ordinary8band0 ordinary8band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary8band0]; linarith)
        (by norm_num [ordinary8band0]; exact h0)
    exact balance_six F a 8 (by decide) ha hz hu hlo hhi
      (by norm_num [capR,targetR]; linarith only [h0])
  · have hl : 67/120≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤55/96
    · exact use_dual ordinary9band0 ordinary9band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary9band0]; linarith)
        (by norm_num [ordinary9band0]; exact h0)
    exact balance_six F a 9 (by decide) ha hz hu hlo hhi
      (by norm_num [capR,targetR]; linarith only [h0])
  · have hl : 67/132≤a := by
      norm_num [capR] at hhi
      norm_num at hLow
      linarith only [hLow,hhi]
    by_cases h0 : a≤55/108
    · exact use_dual ordinary10band0 ordinary10band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary10band0]; linarith)
        (by norm_num [ordinary10band0]; exact h0)
    exact balance_six F a 10 (by decide) ha hz hu hlo hhi
      (by norm_num [capR,targetR]; linarith only [h0])

end JSP000299.ThirdCrossing
