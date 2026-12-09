import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase060 : SixPhaseCertificate 20 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(10633 / 2640), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(2299 / 720), (2359 / 720), 4, 2, 0, false⟩, ⟨(2299 / 720), (2359 / 720), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(10331 / 3960), (5525 / 2079), 2, 3, 0, false⟩, ⟨(10331 / 3960), (18371 / 6930), 6, 2, 1, false⟩, ⟨(18371 / 6930), (6461 / 2400), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(967 / 396), (18181 / 7200), 6, 2, 0, false⟩, ⟨(967 / 396), (18181 / 7200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(18679 / 7920), (1671 / 700), 10, 1, 0, false⟩, ⟨(1671 / 700), (293 / 120), 6, 2, 0, false⟩, ⟨(18679 / 7920), (50623 / 20790), 3, 3, 1, false⟩, ⟨(50623 / 20790), (293 / 120), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(7687 / 3960), (24613 / 12600), 8, 2, 0, false⟩, ⟨(24613 / 12600), (5525 / 2772), 2, 4, 0, false⟩, ⟨(5525 / 2772), (583 / 288), 10, 1, 0, false⟩, ⟨(7687 / 3960), (24613 / 12600), 5, 3, 1, false⟩, ⟨(24613 / 12600), (5525 / 2772), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1273 / 792), (3833 / 2310), 4, 4, 0, false⟩, ⟨(3833 / 2310), (4057 / 2400), 6, 3, 0, false⟩, ⟨(1273 / 792), (3833 / 2310), 4, 4, 1, false⟩, ⟨(3833 / 2310), (4057 / 2400), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [38, 38] 26), .basic (.window [1, 1, 26]), .basic (.window [15, 21, 21, 21])]
  weight := ![(1 / 2), (1 / 2), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), 1, 1, 1, (3 / 4), 1, 1, (1 / 4), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (661 / 990)
  high := (601 / 900)

theorem sixPhase060_verified : sixPhase060.Verified ((203131 / 221760) : ℚ) := by
  exact (show sixPhase060.FastVerified ((203131 / 221760) : ℚ) from by decide +kernel).toVerified

theorem sixPhase060_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((661 / 990) : ℚ) : ℝ)≤A) (hr : A≤(((601 / 900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase060_verified hl hr p src prof mono hzero).trans
    (show (((203131 / 221760) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase060, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase061 : SixPhaseCertificate 18 42 8 2 where
  rows := ![.basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(28999 / 7200), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(7663 / 2400), (6487 / 1980), 4, 2, 0, false⟩, ⟨(7663 / 2400), (6487 / 1980), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(9391 / 3600), (5023 / 1890), 2, 3, 0, false⟩, ⟨(9391 / 3600), (5567 / 2100), 6, 2, 1, false⟩, ⟨(5567 / 2100), (53299 / 19800), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(293 / 120), (49993 / 19800), 6, 2, 0, false⟩, ⟨(293 / 120), (49993 / 19800), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(16979 / 7200), (13789 / 5775), 10, 1, 0, false⟩, ⟨(13789 / 5775), (2417 / 990), 6, 2, 0, false⟩, ⟨(16979 / 7200), (15341 / 6300), 3, 3, 1, false⟩, ⟨(15341 / 6300), (2417 / 990), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(2329 / 1200), (7521 / 3850), 8, 2, 0, false⟩, ⟨(7521 / 3850), (5023 / 2520), 2, 4, 0, false⟩, ⟨(5023 / 2520), (1603 / 792), 10, 1, 0, false⟩, ⟨(2329 / 1200), (7521 / 3850), 5, 3, 1, false⟩, ⟨(7521 / 3850), (5023 / 2520), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1157 / 720), (5227 / 3150), 4, 4, 0, false⟩, ⟨(5227 / 3150), (33463 / 19800), 6, 3, 0, false⟩, ⟨(1157 / 720), (5227 / 3150), 4, 4, 1, false⟩, ⟨(5227 / 3150), (33463 / 19800), 8, 2, 1, false⟩], .basic (.window [9, 9, 30, 30]), .basic (.sublevel [38, 38] 26), .basic (.window [1, 1, 26]), .basic (.window [15, 21, 21, 21])]
  weight := ![1, (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), 1, 1, 1, (3 / 4), 1, 1, (1 / 4), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (601 / 900)
  high := (551 / 825)

theorem sixPhase061_verified : sixPhase061.Verified ((253727 / 277200) : ℚ) := by
  exact (show sixPhase061.FastVerified ((253727 / 277200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase061_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((601 / 900) : ℚ) : ℝ)≤A) (hr : A≤(((551 / 825) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase061_verified hl hr p src prof mono hzero).trans
    (show (((253727 / 277200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase061, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase062 : SixPhaseCertificate 20 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 34 35), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(79747 / 19800), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(5747 / 1800), (2883 / 880), 4, 2, 0, false⟩, ⟨(5747 / 1800), (2883 / 880), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(25823 / 9900), (27628 / 10395), 2, 3, 0, false⟩, ⟨(25823 / 9900), (45928 / 17325), 6, 2, 1, false⟩, ⟨(45928 / 17325), (213179 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(2417 / 990), (22217 / 8800), 6, 2, 0, false⟩, ⟨(2417 / 990), (22217 / 8800), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(46687 / 19800), (55169 / 23100), 10, 1, 0, false⟩, ⟨(55169 / 23100), (9667 / 3960), 6, 2, 0, false⟩, ⟨(46687 / 19800), (126569 / 51975), 3, 3, 1, false⟩, ⟨(126569 / 51975), (9667 / 3960), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(19211 / 9900), (270769 / 138600), 8, 2, 0, false⟩, ⟨(270769 / 138600), (6907 / 3465), 2, 4, 0, false⟩, ⟨(6907 / 3465), (2137 / 1056), 10, 1, 0, false⟩, ⟨(19211 / 9900), (270769 / 138600), 5, 3, 1, false⟩, ⟨(270769 / 138600), (6907 / 3465), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(3181 / 1980), (57499 / 34650), 4, 4, 0, false⟩, ⟨(57499 / 34650), (133823 / 79200), 6, 3, 0, false⟩, ⟨(3181 / 1980), (57499 / 34650), 4, 4, 1, false⟩, ⟨(57499 / 34650), (133823 / 79200), 8, 2, 1, false⟩], .basic (.window [9, 9, 30, 30]), .basic (.sublevel [38, 38] 26), .basic (.window [0, 1, 27]), .basic (.window [15, 21, 21, 21])]
  weight := ![(1 / 2), (3 / 2), (1 / 4), (1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 2), 1, 1, (3 / 2), (3 / 4), 1, 1, (1 / 4), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (551 / 825)
  high := (6613 / 9900)

theorem sixPhase062_verified : sixPhase062.Verified ((338077 / 369600) : ℚ) := by
  exact (show sixPhase062.FastVerified ((338077 / 369600) : ℚ) from by decide +kernel).toVerified

theorem sixPhase062_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((551 / 825) : ℚ) : ℝ)≤A) (hr : A≤(((6613 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase062_verified hl hr p src prof mono hzero).trans
    (show (((338077 / 369600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase062, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase063 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 7 ![⟨(67693 / 79200), (135391 / 155925), 6, 6, 0, false⟩, ⟨(135391 / 155925), (55259 / 62370), 2, 9, 0, false⟩, ⟨(55259 / 62370), (109082 / 121275), 8, 4, 0, false⟩, ⟨(109082 / 121275), (2063 / 2200), 4, 7, 0, false⟩, ⟨(67693 / 79200), (183713 / 207900), 6, 6, 1, false⟩, ⟨(183713 / 207900), (32113 / 34650), 7, 5, 1, false⟩, ⟨(32113 / 34650), (2063 / 2200), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(35443 / 8800), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(2883 / 880), (6389 / 1925), 4, 2, 0, false⟩, ⟨(6389 / 1925), (133037 / 39600), 8, 1, 0, false⟩, ⟨(2883 / 880), (6389 / 1925), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22987 / 7200), (12973 / 3960), 4, 2, 0, false⟩, ⟨(22987 / 7200), (12973 / 3960), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103283 / 39600), (55259 / 20790), 2, 3, 0, false⟩, ⟨(103283 / 39600), (183713 / 69300), 6, 2, 1, false⟩, ⟨(183713 / 69300), (35527 / 13200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9667 / 3960), (99967 / 39600), 6, 2, 0, false⟩, ⟨(9667 / 3960), (99967 / 39600), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186727 / 79200), (9197 / 3850), 10, 1, 0, false⟩, ⟨(9197 / 3850), (537 / 220), 6, 2, 0, false⟩, ⟨(186727 / 79200), (506299 / 207900), 3, 3, 1, false⟩, ⟨(506299 / 207900), (537 / 220), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(2729 / 1200), (93353 / 39600), 10, 1, 0, false⟩, ⟨(81491 / 34650), (93353 / 39600), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76831 / 39600), (135391 / 69300), 8, 2, 0, false⟩, ⟨(135391 / 69300), (55259 / 27720), 2, 4, 0, false⟩, ⟨(55259 / 27720), (3205 / 1584), 10, 1, 0, false⟩, ⟨(76831 / 39600), (135391 / 69300), 5, 3, 1, false⟩, ⟨(135391 / 69300), (55259 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12721 / 7920), (6389 / 3850), 4, 4, 0, false⟩, ⟨(6389 / 3850), (7433 / 4400), 6, 3, 0, false⟩, ⟨(12721 / 7920), (6389 / 3850), 4, 4, 1, false⟩, ⟨(6389 / 3850), (7433 / 4400), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(266083 / 79200), (135391 / 34650), 8, 1, 0, false⟩, ⟨(135391 / 34650), (55259 / 13860), 2, 2, 0, false⟩, ⟨(135391 / 34650), (55259 / 13860), 2, 2, 1, false⟩, ⟨(19891 / 4950), (159493 / 39600), 7, 1, 1, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(266083 / 79200), (71479 / 19800), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 1, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6613 / 9900)
  high := (3307 / 4950)

theorem sixPhase063_verified : sixPhase063.Verified ((399089 / 399168) : ℚ) := by
  exact (show sixPhase063.FastVerified ((399089 / 399168) : ℚ) from by decide +kernel).toVerified

theorem sixPhase063_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6613 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((3307 / 4950) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase063_verified hl hr p src prof mono hzero).trans
    (show (((399089 / 399168) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase063, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase064 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 7 ![⟨(33827 / 39600), (2579 / 2970), 6, 6, 0, false⟩, ⟨(2579 / 2970), (27631 / 31185), 2, 9, 0, false⟩, ⟨(27631 / 31185), (1039 / 1155), 8, 4, 0, false⟩, ⟨(1039 / 1155), (7423 / 7920), 4, 7, 0, false⟩, ⟨(33827 / 39600), (30619 / 34650), 6, 6, 1, false⟩, ⟨(30619 / 34650), (367 / 396), 7, 5, 1, false⟩, ⟨(367 / 396), (7423 / 7920), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(159493 / 39600), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(12973 / 3960), (57503 / 17325), 4, 2, 0, false⟩, ⟨(57503 / 17325), (53213 / 15840), 8, 1, 0, false⟩, ⟨(12973 / 3960), (57503 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(1277 / 400), (5189 / 1584), 4, 2, 0, false⟩, ⟨(1277 / 400), (5189 / 1584), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(51637 / 19800), (27631 / 10395), 2, 3, 0, false⟩, ⟨(51637 / 19800), (30619 / 11550), 6, 2, 1, false⟩, ⟨(30619 / 11550), (42629 / 15840), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(537 / 220), (39983 / 15840), 6, 2, 0, false⟩, ⟨(537 / 220), (39983 / 15840), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(93353 / 39600), (1577 / 660), 10, 1, 0, false⟩, ⟨(1577 / 660), (1933 / 792), 6, 2, 0, false⟩, ⟨(93353 / 39600), (28129 / 11550), 3, 3, 1, false⟩, ⟨(28129 / 11550), (1933 / 792), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(4093 / 1800), (37337 / 15840), 10, 1, 0, false⟩, ⟨(4657 / 1980), (37337 / 15840), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(12803 / 6600), (2579 / 1320), 8, 2, 0, false⟩, ⟨(2579 / 1320), (27631 / 13860), 2, 4, 0, false⟩, ⟨(27631 / 13860), (6409 / 3168), 10, 1, 0, false⟩, ⟨(12803 / 6600), (2579 / 1320), 5, 3, 1, false⟩, ⟨(2579 / 1320), (27631 / 13860), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(6359 / 3960), (57503 / 34650), 4, 4, 0, false⟩, ⟨(57503 / 34650), (26753 / 15840), 6, 3, 0, false⟩, ⟨(6359 / 3960), (57503 / 34650), 4, 4, 1, false⟩, ⟨(57503 / 34650), (26753 / 15840), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(133037 / 39600), (2579 / 660), 8, 1, 0, false⟩, ⟨(2579 / 660), (27631 / 6930), 2, 2, 0, false⟩, ⟨(2579 / 660), (27631 / 6930), 2, 2, 1, false⟩, ⟨(2653 / 660), (63797 / 15840), 7, 1, 1, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(133037 / 39600), (28591 / 7920), 8, 1, 0, false⟩], .basic (.window [8, 9, 11]), .basic (.window [9, 9, 30, 30]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, (7 / 6), (11 / 6), 1, 1, 1, 1, 1, 1, 1, 3, 1, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 6), (1 / 4), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (3307 / 4950)
  high := (147 / 220)

theorem sixPhase064_verified : sixPhase064.Verified ((905809 / 907200) : ℚ) := by
  exact (show sixPhase064.FastVerified ((905809 / 907200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase064_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((3307 / 4950) : ℚ) : ℝ)≤A) (hr : A≤(((147 / 220) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase064_verified hl hr p src prof mono hzero).trans
    (show (((905809 / 907200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase064, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
