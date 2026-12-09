import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase055 : SixPhaseCertificate 28 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 24 25), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 34 35), .reduced 38 1 1 (by decide) 7 ![⟨(13601 / 15840), (45113 / 51975), 6, 6, 0, false⟩, ⟨(45113 / 51975), (11047 / 12474), 2, 9, 0, false⟩, ⟨(11047 / 12474), (36326 / 40425), 8, 4, 0, false⟩, ⟨(36326 / 40425), (18643 / 19800), 4, 7, 0, false⟩, ⟨(13601 / 15840), (12247 / 13860), 6, 6, 1, false⟩, ⟨(12247 / 13860), (32117 / 34650), 7, 5, 1, false⟩, ⟨(32117 / 34650), (18643 / 19800), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 9 ![⟨(307 / 396), (45113 / 57750), 8, 5, 0, false⟩, ⟨(45113 / 57750), (11047 / 13860), 2, 10, 0, false⟩, ⟨(11047 / 13860), (11497 / 13860), 4, 8, 0, false⟩, ⟨(11497 / 13860), (33983 / 39600), 6, 6, 0, false⟩, ⟨(45113 / 57750), (11047 / 13860), 2, 10, 1, false⟩, ⟨(11047 / 13860), (3749 / 4620), 3, 9, 1, false⟩, ⟨(3749 / 4620), (11497 / 13860), 4, 8, 1, false⟩, ⟨(11497 / 13860), (82729 / 97020), 5, 7, 1, false⟩, ⟨(82729 / 97020), (33983 / 39600), 6, 6, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(63799 / 15840), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(511 / 160), (12977 / 3960), 4, 2, 0, false⟩, ⟨(511 / 160), (12977 / 3960), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(20671 / 7920), (11047 / 4158), 2, 3, 0, false⟩, ⟨(20671 / 7920), (12247 / 4620), 6, 2, 1, false⟩, ⟨(12247 / 4620), (106649 / 39600), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(215 / 88), (100043 / 39600), 6, 2, 0, false⟩, ⟨(215 / 88), (100043 / 39600), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(37379 / 15840), (27539 / 11550), 10, 1, 0, false⟩, ⟨(27539 / 11550), (4837 / 1980), 6, 2, 0, false⟩, ⟨(37379 / 15840), (3749 / 1540), 3, 3, 1, false⟩, ⟨(3749 / 1540), (4837 / 1980), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(2549 / 1584), (11497 / 6930), 4, 4, 0, false⟩, ⟨(11497 / 6930), (67013 / 39600), 6, 3, 0, false⟩, ⟨(2549 / 1584), (11497 / 6930), 4, 4, 1, false⟩, ⟨(11497 / 6930), (67013 / 39600), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [21, 39] 10), .basic (.sublevel [38, 38] 26), .basic (.window [0, 1, 27]), .basic (.window [15, 21, 21, 21]), .basic (.window [21, 21, 21, 24, 40]), .basic (.window [21, 21, 21, 33, 40, 40])]
  weight := ![(1 / 2), (1 / 2), (2 / 3), (1 / 12), (1 / 12), (1 / 4), (1 / 12), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (5 / 12), (1 / 4), 1, 1, (7 / 6), (11 / 12), (11 / 12), (11 / 12), (11 / 12), (1 / 3), (1 / 2), (1 / 6), (1 / 4), (1 / 2), (1 / 12), (1 / 12), (1 / 12)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1321 / 1980)
  high := (367 / 550)

theorem sixPhase055_verified : sixPhase055.Verified ((91729063 / 99792000) : ℚ) := by
  exact (show sixPhase055.FastVerified ((91729063 / 99792000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase055_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1321 / 1980) : ℚ) : ℝ)≤A) (hr : A≤(((367 / 550) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase055_verified hl hr p src prof mono hzero).trans
    (show (((91729063 / 99792000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase055, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase056 : SixPhaseCertificate 28 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 24 25), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 34 35), .reduced 38 1 1 (by decide) 7 ![⟨(33983 / 39600), (270691 / 311850), 6, 6, 0, false⟩, ⟨(270691 / 311850), (27619 / 31185), 2, 9, 0, false⟩, ⟨(27619 / 31185), (108991 / 121275), 8, 4, 0, false⟩, ⟨(108991 / 121275), (37267 / 39600), 4, 7, 0, false⟩, ⟨(33983 / 39600), (91853 / 103950), 6, 6, 1, false⟩, ⟨(91853 / 103950), (7137 / 7700), 7, 5, 1, false⟩, ⟨(7137 / 7700), (37267 / 39600), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 9 ![⟨(767 / 990), (270691 / 346500), 8, 5, 0, false⟩, ⟨(270691 / 346500), (27619 / 34650), 2, 10, 0, false⟩, ⟨(27619 / 34650), (57487 / 69300), 4, 8, 0, false⟩, ⟨(57487 / 69300), (67927 / 79200), 6, 6, 0, false⟩, ⟨(270691 / 346500), (27619 / 34650), 2, 10, 1, false⟩, ⟨(27619 / 34650), (253069 / 311850), 3, 9, 1, false⟩, ⟨(253069 / 311850), (57487 / 69300), 4, 8, 1, false⟩, ⟨(57487 / 69300), (206827 / 242550), 5, 7, 1, false⟩, ⟨(206827 / 242550), (67927 / 79200), 6, 6, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(159497 / 39600), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(11497 / 3600), (8651 / 2640), 4, 2, 0, false⟩, ⟨(11497 / 3600), (8651 / 2640), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(51673 / 19800), (27619 / 10395), 2, 3, 0, false⟩, ⟨(51673 / 19800), (91853 / 34650), 6, 2, 1, false⟩, ⟨(91853 / 34650), (213281 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(4837 / 1980), (66689 / 26400), 6, 2, 0, false⟩, ⟨(4837 / 1980), (66689 / 26400), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(93437 / 39600), (55091 / 23100), 10, 1, 0, false⟩, ⟨(55091 / 23100), (9673 / 3960), 6, 2, 0, false⟩, ⟨(93437 / 39600), (253069 / 103950), 3, 3, 1, false⟩, ⟨(253069 / 103950), (9673 / 3960), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(6371 / 3960), (57487 / 34650), 4, 4, 0, false⟩, ⟨(57487 / 34650), (133997 / 79200), 6, 3, 0, false⟩, ⟨(6371 / 3960), (57487 / 34650), 4, 4, 1, false⟩, ⟨(57487 / 34650), (133997 / 79200), 8, 2, 1, false⟩], .basic (.window [8, 9, 11]), .basic (.window [9, 9, 30, 30]), .basic (.sublevel [21, 39] 10), .basic (.sublevel [38, 38] 26), .basic (.window [0, 1, 27]), .basic (.window [15, 21, 21, 21]), .basic (.window [21, 21, 21, 24, 40]), .basic (.window [21, 21, 21, 33, 40, 40])]
  weight := ![(1 / 2), (1 / 6), 1, (1 / 12), (1 / 12), (1 / 4), (1 / 12), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (5 / 12), (1 / 4), 1, 1, (7 / 6), (11 / 12), (11 / 12), (11 / 12), (11 / 12), (1 / 6), (1 / 3), (1 / 6), (1 / 4), (1 / 2), (1 / 12), (1 / 12), (1 / 12)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (367 / 550)
  high := (6607 / 9900)

theorem sixPhase056_verified : sixPhase056.Verified ((16667437 / 18144000) : ℚ) := by
  exact (show sixPhase056.FastVerified ((16667437 / 18144000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase056_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((367 / 550) : ℚ) : ℝ)≤A) (hr : A≤(((6607 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase056_verified hl hr p src prof mono hzero).trans
    (show (((16667437 / 18144000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase056, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase057 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 24 25), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 7 ![⟨(67927 / 79200), (19336 / 22275), 6, 6, 0, false⟩, ⟨(19336 / 22275), (55241 / 62370), 2, 9, 0, false⟩, ⟨(55241 / 62370), (15572 / 17325), 8, 4, 0, false⟩, ⟨(15572 / 17325), (776 / 825), 4, 7, 0, false⟩, ⟨(67927 / 79200), (183707 / 207900), 6, 6, 1, false⟩, ⟨(183707 / 207900), (2294 / 2475), 7, 5, 1, false⟩, ⟨(2294 / 2475), (776 / 825), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 9 ![⟨(511 / 660), (9668 / 12375), 8, 5, 0, false⟩, ⟨(9668 / 12375), (55241 / 69300), 2, 10, 0, false⟩, ⟨(55241 / 69300), (19163 / 23100), 4, 8, 0, false⟩, ⟨(19163 / 23100), (4243 / 4950), 6, 6, 0, false⟩, ⟨(9668 / 12375), (55241 / 69300), 2, 10, 1, false⟩, ⟨(55241 / 69300), (506161 / 623700), 3, 9, 1, false⟩, ⟨(506161 / 623700), (19163 / 23100), 4, 8, 1, false⟩, ⟨(19163 / 23100), (413663 / 485100), 5, 7, 1, false⟩, ⟨(413663 / 485100), (4243 / 4950), 6, 6, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(106331 / 26400), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22993 / 7200), (1622 / 495), 4, 2, 0, false⟩, ⟨(22993 / 7200), (1622 / 495), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103337 / 39600), (55241 / 20790), 2, 3, 0, false⟩, ⟨(103337 / 39600), (183707 / 69300), 6, 2, 1, false⟩, ⟨(183707 / 69300), (1481 / 550), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9673 / 3960), (12503 / 4950), 6, 2, 0, false⟩, ⟨(9673 / 3960), (12503 / 4950), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186853 / 79200), (656 / 275), 10, 1, 0, false⟩, ⟨(656 / 275), (403 / 165), 6, 2, 0, false⟩, ⟨(186853 / 79200), (506161 / 207900), 3, 3, 1, false⟩, ⟨(506161 / 207900), (403 / 165), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12739 / 7920), (19163 / 11550), 4, 4, 0, false⟩, ⟨(19163 / 11550), (2791 / 1650), 6, 3, 0, false⟩, ⟨(12739 / 7920), (19163 / 11550), 4, 4, 1, false⟩, ⟨(19163 / 11550), (2791 / 1650), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [21, 39] 10), .basic (.sublevel [38, 38] 26), .basic (.window [1, 1, 26]), .basic (.window [15, 21, 21, 21]), .basic (.window [21, 21, 21, 24, 40]), .basic (.window [21, 21, 21, 33, 40, 40])]
  weight := ![(1 / 2), (5 / 12), (1 / 12), (1 / 12), (1 / 12), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (5 / 12), (1 / 4), 1, 1, (11 / 12), (11 / 12), (11 / 12), (11 / 12), (11 / 12), (1 / 3), (1 / 2), (1 / 6), (1 / 4), (1 / 2), (1 / 12), (1 / 12), (1 / 12)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6607 / 9900)
  high := (1652 / 2475)

theorem sixPhase057_verified : sixPhase057.Verified ((45804797 / 49896000) : ℚ) := by
  exact (show sixPhase057.FastVerified ((45804797 / 49896000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase057_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6607 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((1652 / 2475) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase057_verified hl hr p src prof mono hzero).trans
    (show (((45804797 / 49896000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase057, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase058 : SixPhaseCertificate 20 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(19937 / 4950), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(479 / 150), (25951 / 7920), 4, 2, 0, false⟩, ⟨(479 / 150), (25951 / 7920), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(6458 / 2475), (3946 / 1485), 2, 3, 0, false⟩, ⟨(6458 / 2475), (729 / 275), 6, 2, 1, false⟩, ⟨(729 / 275), (213247 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(403 / 165), (200029 / 79200), 6, 2, 0, false⟩, ⟨(403 / 165), (200029 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(11677 / 4950), (55117 / 23100), 10, 1, 0, false⟩, ⟨(55117 / 23100), (9671 / 3960), 6, 2, 0, false⟩, ⟨(11677 / 4950), (6026 / 2475), 3, 3, 1, false⟩, ⟨(6026 / 2475), (9671 / 3960), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(534 / 275), (90239 / 46200), 8, 2, 0, false⟩, ⟨(90239 / 46200), (1973 / 990), 2, 4, 0, false⟩, ⟨(1973 / 990), (6415 / 3168), 10, 1, 0, false⟩, ⟨(534 / 275), (90239 / 46200), 5, 3, 1, false⟩, ⟨(90239 / 46200), (1973 / 990), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(796 / 495), (8213 / 4950), 4, 4, 0, false⟩, ⟨(8213 / 4950), (133939 / 79200), 6, 3, 0, false⟩, ⟨(796 / 495), (8213 / 4950), 4, 4, 1, false⟩, ⟨(8213 / 4950), (133939 / 79200), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [38, 38] 26), .basic (.window [1, 1, 26]), .basic (.window [15, 21, 21, 21])]
  weight := ![(1 / 2), (1 / 2), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), 1, 1, 1, (3 / 4), 1, 1, (1 / 4), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1652 / 2475)
  high := (2203 / 3300)

theorem sixPhase058_verified : sixPhase058.Verified ((145307 / 158400) : ℚ) := by
  exact (show sixPhase058.FastVerified ((145307 / 158400) : ℚ) from by decide +kernel).toVerified

theorem sixPhase058_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1652 / 2475) : ℚ) : ℝ)≤A) (hr : A≤(((2203 / 3300) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase058_verified hl hr p src prof mono hzero).trans
    (show (((145307 / 158400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase058, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase059 : SixPhaseCertificate 22 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 34 35), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(318991 / 79200), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22991 / 7200), (865 / 264), 4, 2, 0, false⟩, ⟨(22991 / 7200), (865 / 264), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103319 / 39600), (55247 / 20790), 2, 3, 0, false⟩, ⟨(103319 / 39600), (183709 / 69300), 6, 2, 1, false⟩, ⟨(183709 / 69300), (21323 / 7920), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9671 / 3960), (6667 / 2640), 6, 2, 0, false⟩, ⟨(9671 / 3960), (6667 / 2640), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186811 / 79200), (5513 / 2310), 10, 1, 0, false⟩, ⟨(5513 / 2310), (967 / 396), 6, 2, 0, false⟩, ⟨(186811 / 79200), (506207 / 207900), 3, 3, 1, false⟩, ⟨(506207 / 207900), (967 / 396), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76883 / 39600), (27073 / 13860), 8, 2, 0, false⟩, ⟨(27073 / 13860), (55247 / 27720), 2, 4, 0, false⟩, ⟨(55247 / 27720), (1069 / 528), 10, 1, 0, false⟩, ⟨(76883 / 39600), (27073 / 13860), 5, 3, 1, false⟩, ⟨(27073 / 13860), (55247 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12733 / 7920), (57493 / 34650), 4, 4, 0, false⟩, ⟨(57493 / 34650), (13391 / 7920), 6, 3, 0, false⟩, ⟨(12733 / 7920), (57493 / 34650), 4, 4, 1, false⟩, ⟨(57493 / 34650), (13391 / 7920), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [38, 38] 26), .basic (.window [0, 1, 27]), .basic (.window [15, 21, 21, 21])]
  weight := ![(1 / 2), (1 / 2), 1, (1 / 4), (1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 2), 1, 1, (3 / 2), (3 / 4), 1, 1, (1 / 4), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2203 / 3300)
  high := (661 / 990)

theorem sixPhase059_verified : sixPhase059.Verified ((42353 / 46200) : ℚ) := by
  exact (show sixPhase059.FastVerified ((42353 / 46200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase059_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2203 / 3300) : ℚ) : ℝ)≤A) (hr : A≤(((661 / 990) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase059_verified hl hr p src prof mono hzero).trans
    (show (((42353 / 46200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase059, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
