import JSP000299.SecondCrossingTable

namespace JSP000299.SecondCrossing
open Certificates

noncomputable def targetR : ℝ := 56/3
noncomputable def capR : ℝ := 307/55

private theorem use_dual {m L : ℕ} (d : NaturalLayerDual m L) (hd : d.Valid targetQ capQ)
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
    (hL : 4≤L) (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤5) (hhi : capR≤((L:ℝ)+1)*a) :
    F capR≤1 := by
  apply balanced_budget_le_one F targetR a capR 5 L (by decide) (by omega) ha hz hu
    (hlo.trans (by norm_num [capR])) hhi (by norm_num [capR,targetR]) hlo
  let J := 5*(L-1)/2
  have H : 5*J+5≥9*L+4 := by dsimp only [J]; omega
  have HR : 5*(J:ℝ)+5≥9*(L:ℝ)+4 := by exact_mod_cast H
  have HH := mul_le_mul_of_nonneg_right HR ha.positive.le
  have HC := mul_le_mul_of_nonneg_left hhi (show (0:ℝ)≤4 by norm_num)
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

/-- All ordinary L≥4 at 921/3080 and the two table-covered parts of L=3.
The expensive middle geometry is not hidden in a numerical row. -/
theorem ordinary_layers (F : ℝ→ℝ) (a : ℝ) (L : ℕ) (hL : 3≤L)
    (ha : TrueAperyModulus F targetR a) (hz : ∀ t≤a, F t=0)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a)
    (hthree : L=3 → a≤5/3) : F capR≤1 := by
  by_cases h9 : 9≤L
  · have HL : (8:ℝ)*((L:ℝ)+1)≤10*((L:ℝ)-1) := by
      have H : (9:ℝ)≤(L:ℝ) := by exact_mod_cast h9
      linarith
    have HH := mul_le_mul_of_nonneg_right HL ha.positive.le
    have HC := mul_le_mul_of_nonneg_left hhi (show (0:ℝ)≤8 by norm_num)
    apply balance_six F a L (by omega) ha hz hu hlo hhi
    norm_num [capR,targetR] at HC ⊢
    nlinarith only [HH,HC]
  by_cases hLow : 4≤L ∧ (L:ℝ)*a≤5
  · exact balance_low F a L hLow.1 ha hz hu hLow.2 hhi
  have hcases : L=3∨L=4∨L=5∨L=6∨L=7∨L=8 := by omega
  rcases hcases with h|h|h|h|h|h
  · subst L
    by_cases h1 : a≤14/9
    · exact use_dual l3lo l3lo_valid F a ha hlo hhi hz
        (by norm_num [l3lo]; norm_num [capR] at hhi; linarith)
        (by norm_num [l3lo]; exact h1)
    · exact use_dual l3hi l3hi_valid F a ha hlo hhi hz
        (by norm_num [l3hi]; linarith) (by norm_num [l3hi]; exact hthree rfl)
  · subst L
    have hl : 5/4≤a := by
      have HH : ¬(4:ℝ)*a≤5 := fun hv => hLow ⟨by decide,by norm_num; exact hv⟩
      linarith
    by_cases h1 : a≤4/3
    · exact use_dual l4lo l4lo_valid F a ha hlo hhi hz (by norm_num [l4lo]; exact hl)
        (by norm_num [l4lo]; exact h1)
    by_cases h2 : a≤25/18
    · exact use_dual l4md l4md_valid F a ha hlo hhi hz (by norm_num [l4md]; linarith)
        (by norm_num [l4md]; exact h2)
    · exact use_dual l4hi l4hi_valid F a ha hlo hhi hz (by norm_num [l4hi]; linarith)
        (by norm_num [l4hi]; norm_num [capR] at hlo; linarith)
  · subst L
    have hl : 1≤a := by
      have HH : ¬(5:ℝ)*a≤5 := fun hv => hLow ⟨by decide,by norm_num; linarith only [hv]⟩
      linarith
    by_cases h1 : a≤38/35
    · exact use_dual l5lo l5lo_valid F a ha hlo hhi hz (by norm_num [l5lo]; exact hl)
        (by norm_num [l5lo]; exact h1)
    by_cases h2 : a≤182/165
    · exact use_dual l5hi l5hi_valid F a ha hlo hhi hz (by norm_num [l5hi]; linarith)
        (by norm_num [l5hi]; exact h2)
    · exact balance_six F a 5 (by decide) ha hz hu hlo hhi
        (by norm_num [capR,targetR]; linarith)
  · subst L
    have hl : 5/6≤a := by
      have HH : ¬(6:ℝ)*a≤5 := fun hv => hLow ⟨by decide,by norm_num; exact hv⟩
      linarith
    by_cases H : a≤728/825
    · exact use_dual l6 l6_valid F a ha hlo hhi hz (by norm_num [l6]; exact hl)
        (by norm_num [l6]; exact H)
    · exact balance_six F a 6 (by decide) ha hz hu hlo hhi (by norm_num [capR,targetR]; linarith)
  · subst L
    have hl : 5/7≤a := by
      have HH : ¬(7:ℝ)*a≤5 := fun hv => hLow ⟨by decide,by norm_num; exact hv⟩
      linarith
    by_cases H : a≤364/495
    · exact use_dual l7 l7_valid F a ha hlo hhi hz (by norm_num [l7]; exact hl)
        (by norm_num [l7]; exact H)
    · exact balance_six F a 7 (by decide) ha hz hu hlo hhi (by norm_num [capR,targetR]; linarith)
  · subst L
    have hl : 5/8≤a := by
      have HH : ¬(8:ℝ)*a≤5 := fun hv => hLow ⟨by decide,by norm_num; exact hv⟩
      linarith
    by_cases H : a≤104/165
    · exact use_dual l8 l8_valid F a ha hlo hhi hz (by norm_num [l8]; exact hl)
        (by norm_num [l8]; exact H)
    · exact balance_six F a 8 (by decide) ha hz hu hlo hhi (by norm_num [capR,targetR]; linarith)

end JSP000299.SecondCrossing
