import JSP000299.FourthCrossingTable
import Mathlib.Tactic.IntervalCases

namespace JSP000299.FourthCrossing
open Certificates

noncomputable def targetR : ℝ := 12
noncomputable def capR : ℝ := 23/5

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


private theorem balance_five (F : ℝ→ℝ) (a : ℝ) (L : ℕ) (hL : 6≤L)
    (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a)
    (hcut : 6≤((↑(5*(L-1)/2:ℕ):ℝ)+1-(L:ℝ))*a) : F capR≤1 := by
  apply balanced_budget_le_one F targetR a capR 5 L (by decide) (by omega) ha hz hu
    hlo hhi (by norm_num [capR,targetR]) (hlo.trans (by norm_num [capR]))
  norm_num [capR,targetR]
  linarith only [hcut]

/-- For L=6 above its last rational chamber, the five row sum
is bounded by 5a/4 and the sixth true layer by physical width. -/
theorem six_tail (F : ℝ→ℝ) (a : ℝ)
    (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hl : 6*a≤capR) (hh : capR≤7*a) (hA : 16/21≤a) : F capR≤1 := by
  let C := capR
  let N := targetR
  have hC : C=23/5 := rfl
  have hT : N=12 := rfl
  have ha0 := ha.positive
  let R := aperyMass F a
  have row (g : List (ℕ×ℝ)) (h : ∀ t∈g, 0≤t.2)
      (hb : (g.map (fun t => (t.1:ℝ)*t.2)).sum≤N+a) :
      (g.map (fun t => (t.1:ℝ)*R t.2)).sum≤a := real_apery_row_bound F ha g h hb
  have h1 := row [(2,C),(2,C-4*a)] (by simp; constructor <;> linarith only [hC,hl,ha0])
    (by norm_num; linarith only [hC,hT,hA])
  have h2 := row [(1,C),(1,C-a),(1,C-3*a),(1,C-4*a)]
    (by simp; exact ⟨by linarith only [hC],by linarith only [hl,ha0],
      by linarith only [hl,ha0],by linarith only [hl,ha0]⟩)
    (by norm_num; linarith only [hC,hT,hA])
  have h3 := row [(1,C-a),(2,C-2*a),(1,C-3*a)]
    (by simp; exact ⟨by linarith only [hl,ha0],by linarith only [hl,ha0],by linarith only [hl,ha0]⟩)
    (by norm_num; linarith only [hC,hT,hA])
  norm_num at h1 h2 h3
  have hs : F C=R C+R (C-a)+R (C-2*a)+R (C-3*a)+R (C-4*a)+F (C-5*a) := by
    dsimp only [R,aperyMass]
    rw [show C-a-a=C-2*a by ring,show C-2*a-a=C-3*a by ring,
      show C-3*a-a=C-4*a by ring,show C-4*a-a=C-5*a by ring]
    ring
  have H := hu a (C-5*a) (by linarith only [hl])
  rw [hz a le_rfl,sub_zero] at H
  change F C≤1
  linarith only [h1,h2,h3,H,hs,hC,hA]

/-- All ordinary layers >=6 at 23/60. Uniform balance handles every
L>=17, hence no separate continuous-area error estimate is needed. -/
theorem ordinary_ge_six (F : ℝ→ℝ) (a : ℝ) (L : ℕ) (hL : 6≤L)
    (ha : TrueAperyModulus F targetR a)
    (hz : ∀ t≤a, F t=0) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤capR) (hhi : capR≤((L:ℝ)+1)*a) : F capR≤1 := by
  let J := 5*(L-1)/2
  by_cases h17 : 17≤L
  · have HT : 53*L+30≤23*J+23 := by dsimp only [J]; omega
    have HR : 53*(L:ℝ)+30≤23*(J:ℝ)+23 := by exact_mod_cast HT
    have HH := mul_le_mul_of_nonneg_right HR ha.positive.le
    have HC := mul_le_mul_of_nonneg_left hhi (show (0:ℝ)≤30 by norm_num)
    apply balance_five F a L hL ha hz hu hlo hhi
    change (6:ℝ)≤((J:ℝ)+1-(L:ℝ))*a
    norm_num [capR] at HC
    nlinarith only [HH,HC]
  interval_cases L
  · have hbase : 23/35≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤19/27
    · exact use_dual ordinary6band0 ordinary6band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band0]; linarith only [hbase])
        (by norm_num [ordinary6band0]; exact h1)
    by_cases h2 : a≤35/48
    · exact use_dual ordinary6band1 ordinary6band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band1]; linarith only [hbase,le_of_not_ge h1])
        (by norm_num [ordinary6band1]; exact h2)
    by_cases h3 : a≤52/69
    · exact use_dual ordinary6band2 ordinary6band2_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band2]; linarith only [hbase,le_of_not_ge h2])
        (by norm_num [ordinary6band2]; exact h3)
    by_cases h4 : a≤16/21
    · exact use_dual ordinary6band3 ordinary6band3_valid F a ha hlo hhi hz
        (by norm_num [ordinary6band3]; linarith only [hbase,le_of_not_ge h3])
        (by norm_num [ordinary6band3]; exact h4)
    exact six_tail F a ha hz hu (by norm_num at hlo; exact hlo)
      (by norm_num at hhi; exact hhi) (le_of_not_ge h4)
  · have hbase : 23/40≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤3/5
    · exact use_dual ordinary7band0 ordinary7band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary7band0]; linarith only [hbase])
        (by norm_num [ordinary7band0]; exact h1)
    by_cases h2 : a≤160/249
    · exact use_dual ordinary7band1 ordinary7band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary7band1]; linarith only [hbase,le_of_not_ge h1])
        (by norm_num [ordinary7band1]; exact h2)
    by_cases h3 : a≤23/35
    · exact use_dual ordinary7band2 ordinary7band2_valid F a ha hlo hhi hz
        (by norm_num [ordinary7band2]; linarith only [hbase,le_of_not_ge h2])
        (by norm_num [ordinary7band2]; exact h3)
    norm_num [capR] at hlo
    linarith only [hlo,lt_of_not_ge h3]
  · have hbase : 23/45≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤6/11
    · exact use_dual ordinary8band0 ordinary8band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary8band0]; linarith only [hbase])
        (by norm_num [ordinary8band0]; exact h1)
    by_cases h2 : a≤23/40
    · exact use_dual ordinary8band1 ordinary8band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary8band1]; linarith only [hbase,le_of_not_ge h1])
        (by norm_num [ordinary8band1]; exact h2)
    norm_num [capR] at hlo
    linarith only [hlo,lt_of_not_ge h2]
  · have hbase : 23/50≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤1/2
    · exact use_dual ordinary9band0 ordinary9band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary9band0]; linarith only [hbase])
        (by norm_num [ordinary9band0]; exact h1)
    apply balance_five F a 9 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]
  · have hbase : 23/55≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤29/65
    · exact use_dual ordinary10band0 ordinary10band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary10band0]; linarith only [hbase])
        (by norm_num [ordinary10band0]; exact h1)
    by_cases h2 : a≤23/50
    · exact use_dual ordinary10band1 ordinary10band1_valid F a ha hlo hhi hz
        (by norm_num [ordinary10band1]; linarith only [hbase,le_of_not_ge h1])
        (by norm_num [ordinary10band1]; exact h2)
    norm_num [capR] at hlo
    linarith only [hlo,lt_of_not_ge h2]
  · have hbase : 23/60≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤2/5
    · exact use_dual ordinary11band0 ordinary11band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary11band0]; linarith only [hbase])
        (by norm_num [ordinary11band0]; exact h1)
    apply balance_five F a 11 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]
  · have hbase : 23/65≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤3/8
    · exact use_dual ordinary12band0 ordinary12band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary12band0]; linarith only [hbase])
        (by norm_num [ordinary12band0]; exact h1)
    apply balance_five F a 12 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]
  · have hbase : 23/70≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤1/3
    · exact use_dual ordinary13band0 ordinary13band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary13band0]; linarith only [hbase])
        (by norm_num [ordinary13band0]; exact h1)
    apply balance_five F a 13 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]
  · have hbase : 23/75≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤6/19
    · exact use_dual ordinary14band0 ordinary14band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary14band0]; linarith only [hbase])
        (by norm_num [ordinary14band0]; exact h1)
    apply balance_five F a 14 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]
  · have hbase : 23/80≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    apply balance_five F a 15 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [hbase]
  · have hbase : 23/85≤a := by
      norm_num [capR] at hhi
      linarith only [hhi]
    by_cases h1 : a≤3/11
    · exact use_dual ordinary16band0 ordinary16band0_valid F a ha hlo hhi hz
        (by norm_num [ordinary16band0]; linarith only [hbase])
        (by norm_num [ordinary16band0]; exact h1)
    apply balance_five F a 16 (by decide) ha hz hu hlo hhi
    norm_num
    linarith only [le_of_not_ge h1]

end JSP000299.FourthCrossing
