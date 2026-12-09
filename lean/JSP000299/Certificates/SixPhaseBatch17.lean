import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase085 : SixPhaseCertificate 31 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 37 38), .reduced 38 1 1 (by decide) 8 ![⟨(13367 / 15840), (6454 / 7425), 6, 6, 0, false⟩, ⟨(6454 / 7425), (11065 / 12474), 2, 9, 0, false⟩, ⟨(11065 / 12474), (248 / 275), 8, 4, 0, false⟩, ⟨(248 / 275), (9179 / 9900), 4, 7, 0, false⟩, ⟨(13367 / 15840), (82783 / 97020), 5, 7, 1, false⟩, ⟨(82783 / 97020), (1361 / 1540), 6, 6, 1, false⟩, ⟨(1361 / 1540), (2293 / 2475), 7, 5, 1, false⟩, ⟨(2293 / 2475), (9179 / 9900), 8, 4, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(53177 / 15840), (8516 / 2475), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(5185 / 1584), (11509 / 3465), 4, 2, 0, false⟩, ⟨(11509 / 3465), (66469 / 19800), 8, 1, 0, false⟩, ⟨(5185 / 1584), (11509 / 3465), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(1531 / 480), (6481 / 1980), 4, 2, 0, false⟩, ⟨(1531 / 480), (6481 / 1980), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(868 / 275), (5741 / 1800), 4, 2, 0, false⟩, ⟨(12299 / 3960), (868 / 275), 9, 1, 1, false⟩, ⟨(868 / 275), (5741 / 1800), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(20617 / 7920), (6454 / 2475), 6, 2, 0, false⟩, ⟨(6454 / 2475), (11065 / 4158), 2, 3, 0, false⟩, ⟨(20617 / 7920), (4083 / 1540), 6, 2, 1, false⟩, ⟨(4083 / 1540), (53197 / 19800), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(643 / 264), (49879 / 19800), 6, 2, 0, false⟩, ⟨(643 / 264), (33787 / 13860), 3, 3, 1, false⟩, ⟨(33787 / 13860), (49879 / 19800), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(37253 / 15840), (1981 / 825), 10, 1, 0, false⟩, ⟨(1981 / 825), (2411 / 990), 6, 2, 0, false⟩, ⟨(5831 / 2475), (2411 / 990), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(1701 / 880), (3227 / 1650), 8, 2, 0, false⟩, ⟨(3227 / 1650), (11065 / 5544), 2, 4, 0, false⟩, ⟨(11065 / 5544), (1597 / 792), 10, 1, 0, false⟩, ⟨(1701 / 880), (3227 / 1650), 5, 3, 1, false⟩, ⟨(3227 / 1650), (11065 / 5544), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(8879 / 5280), (8737 / 4950), 6, 3, 0, false⟩, ⟨(8879 / 5280), (8737 / 4950), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(2531 / 1584), (11509 / 6930), 4, 4, 0, false⟩, ⟨(11509 / 6930), (33289 / 19800), 6, 3, 0, false⟩, ⟨(2531 / 1584), (11509 / 6930), 4, 4, 1, false⟩, ⟨(11509 / 6930), (33289 / 19800), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(53177 / 15840), (18691 / 4950), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(53177 / 15840), (14621 / 3960), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 0, 38, 39]), .basic (.window [0, 30, 30, 30, 36]), .basic (.window [30, 30, 30, 30, 30, 37, 38])]
  weight := ![1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, (1 / 9), (1 / 3), 3, 1, 1, 3, 1, 1, 2, 1, 1, (8 / 9), (8 / 9), 1, 1, (1 / 9), (1 / 3), (1 / 9), (1 / 9)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1327 / 1980)
  high := (553 / 825)

theorem sixPhase085_verified : sixPhase085.Verified ((397099 / 415800) : ℚ) := by
  exact (show sixPhase085.FastVerified ((397099 / 415800) : ℚ) from by decide +kernel).toVerified

theorem sixPhase085_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1327 / 1980) : ℚ) : ℝ)≤A) (hr : A≤(((553 / 825) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase085_verified hl hr p src prof mono hzero).trans
    (show (((397099 / 415800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase085, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase086 : SixPhaseCertificate 30 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .reduced 38 1 1 (by decide) 8 ![⟨(16699 / 19800), (271081 / 311850), 6, 6, 0, false⟩, ⟨(271081 / 311850), (3952 / 4455), 2, 9, 0, false⟩, ⟨(3952 / 4455), (109381 / 121275), 8, 4, 0, false⟩, ⟨(109381 / 121275), (36697 / 39600), 4, 7, 0, false⟩, ⟨(16699 / 19800), (14783 / 17325), 5, 7, 1, false⟩, ⟨(14783 / 17325), (6562 / 7425), 6, 6, 1, false⟩, ⟨(6562 / 7425), (21401 / 23100), 7, 5, 1, false⟩, ⟨(21401 / 23100), (36697 / 39600), 8, 4, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(66469 / 19800), (34063 / 9900), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(6481 / 1980), (8221 / 2475), 4, 2, 0, false⟩, ⟨(8221 / 2475), (265867 / 79200), 8, 1, 0, false⟩, ⟨(6481 / 1980), (8221 / 2475), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(5741 / 1800), (8641 / 2640), 4, 2, 0, false⟩, ⟨(5741 / 1800), (8641 / 2640), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(109381 / 34650), (22963 / 7200), 4, 2, 0, false⟩, ⟨(15373 / 4950), (109381 / 34650), 9, 1, 1, false⟩, ⟨(109381 / 34650), (22963 / 7200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(25769 / 9900), (271081 / 103950), 6, 2, 0, false⟩, ⟨(271081 / 103950), (3952 / 1485), 2, 3, 0, false⟩, ⟨(25769 / 9900), (6562 / 2475), 6, 2, 1, false⟩, ⟨(6562 / 2475), (212771 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(2411 / 990), (66499 / 26400), 6, 2, 0, false⟩, ⟨(2411 / 990), (18101 / 7425), 3, 3, 1, false⟩, ⟨(18101 / 7425), (66499 / 26400), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(46561 / 19800), (55481 / 23100), 10, 1, 0, false⟩, ⟨(55481 / 23100), (9643 / 3960), 6, 2, 0, false⟩, ⟨(54427 / 23100), (9643 / 3960), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(19133 / 9900), (271081 / 138600), 8, 2, 0, false⟩, ⟨(271081 / 138600), (988 / 495), 2, 4, 0, false⟩, ⟨(988 / 495), (2129 / 1056), 10, 1, 0, false⟩, ⟨(19133 / 9900), (271081 / 138600), 5, 3, 1, false⟩, ⟨(271081 / 138600), (988 / 495), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(33289 / 19800), (11647 / 6600), 6, 3, 0, false⟩, ⟨(33289 / 19800), (11647 / 6600), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(3163 / 1980), (8221 / 4950), 4, 4, 0, false⟩, ⟨(8221 / 4950), (133127 / 79200), 6, 3, 0, false⟩, ⟨(3163 / 1980), (8221 / 4950), 4, 4, 1, false⟩, ⟨(8221 / 4950), (133127 / 79200), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(66469 / 19800), (8307 / 2200), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(66469 / 19800), (58483 / 15840), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 0, 38, 39]), .basic (.window [0, 30, 30, 30, 36]), .basic (.window [30, 30, 30, 30, 38, 38, 39, 39])]
  weight := ![1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, (5 / 12), 3, 1, 1, 3, 1, 1, 2, 1, 1, (5 / 6), (5 / 6), 1, 1, (1 / 6), (1 / 4), (1 / 6), (1 / 12)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (553 / 825)
  high := (6637 / 9900)

theorem sixPhase086_verified : sixPhase086.Verified ((1585499 / 1663200) : ℚ) := by
  exact (show sixPhase086.FastVerified ((1585499 / 1663200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase086_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((553 / 825) : ℚ) : ℝ)≤A) (hr : A≤(((6637 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase086_verified hl hr p src prof mono hzero).trans
    (show (((1585499 / 1663200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase086, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase087 : SixPhaseCertificate 30 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .reduced 38 1 1 (by decide) 7 ![⟨(66757 / 79200), (135547 / 155925), 6, 6, 0, false⟩, ⟨(135547 / 155925), (55331 / 62370), 2, 9, 0, false⟩, ⟨(55331 / 62370), (109394 / 121275), 8, 4, 0, false⟩, ⟨(109394 / 121275), (6113 / 6600), 4, 7, 0, false⟩, ⟨(66757 / 79200), (413933 / 485100), 5, 7, 1, false⟩, ⟨(413933 / 485100), (183737 / 207900), 6, 6, 1, false⟩, ⟨(183737 / 207900), (6113 / 6600), 7, 5, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(265867 / 79200), (5677 / 1650), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(8641 / 2640), (19183 / 5775), 4, 2, 0, false⟩, ⟨(19183 / 5775), (132929 / 39600), 8, 1, 0, false⟩, ⟨(8641 / 2640), (19183 / 5775), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22963 / 7200), (12961 / 3960), 4, 2, 0, false⟩, ⟨(22963 / 7200), (12961 / 3960), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(54697 / 17325), (3827 / 1200), 4, 2, 0, false⟩, ⟨(61489 / 19800), (54697 / 17325), 9, 1, 1, false⟩, ⟨(54697 / 17325), (3827 / 1200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(103067 / 39600), (135547 / 51975), 6, 2, 0, false⟩, ⟨(135547 / 51975), (55331 / 20790), 2, 3, 0, false⟩, ⟨(103067 / 39600), (183737 / 69300), 6, 2, 1, false⟩, ⟨(183737 / 69300), (35459 / 13200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(9643 / 3960), (99739 / 39600), 6, 2, 0, false⟩, ⟨(9643 / 3960), (506851 / 207900), 3, 3, 1, false⟩, ⟨(506851 / 207900), (99739 / 39600), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(186223 / 79200), (9249 / 3850), 10, 1, 0, false⟩, ⟨(9249 / 3850), (1607 / 660), 6, 2, 0, false⟩, ⟨(81647 / 34650), (1607 / 660), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76519 / 39600), (135547 / 69300), 8, 2, 0, false⟩, ⟨(135547 / 69300), (55331 / 27720), 2, 4, 0, false⟩, ⟨(55331 / 27720), (3193 / 1584), 10, 1, 0, false⟩, ⟨(76519 / 39600), (135547 / 69300), 5, 3, 1, false⟩, ⟨(135547 / 69300), (55331 / 27720), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(133127 / 79200), (17467 / 9900), 6, 3, 0, false⟩, ⟨(133127 / 79200), (17467 / 9900), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12649 / 7920), (19183 / 11550), 4, 4, 0, false⟩, ⟨(19183 / 11550), (22183 / 13200), 6, 3, 0, false⟩, ⟨(12649 / 7920), (19183 / 11550), 4, 4, 1, false⟩, ⟨(19183 / 11550), (22183 / 13200), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(265867 / 79200), (37381 / 9900), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(265867 / 79200), (3249 / 880), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 0, 38, 39]), .basic (.window [0, 30, 30, 30, 36]), .basic (.window [0, 30, 30, 38, 38, 39])]
  weight := ![1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, (1 / 3), 3, 1, 1, 3, 1, 1, 2, 1, 1, (5 / 6), (5 / 6), 1, 1, (1 / 6), (1 / 6), (1 / 6), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6637 / 9900)
  high := (3319 / 4950)

theorem sixPhase087_verified : sixPhase087.Verified ((452153 / 475200) : ℚ) := by
  exact (show sixPhase087.FastVerified ((452153 / 475200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase087_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6637 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((3319 / 4950) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase087_verified hl hr p src prof mono hzero).trans
    (show (((452153 / 475200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase087, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase088 : SixPhaseCertificate 31 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 7 ![⟨(33359 / 39600), (3347 / 3850), 6, 6, 0, false⟩, ⟨(3347 / 3850), (27667 / 31185), 2, 9, 0, false⟩, ⟨(27667 / 31185), (36469 / 40425), 8, 4, 0, false⟩, ⟨(36469 / 40425), (36659 / 39600), 4, 7, 0, false⟩, ⟨(33359 / 39600), (206971 / 242550), 5, 7, 1, false⟩, ⟨(206971 / 242550), (30623 / 34650), 6, 6, 1, false⟩, ⟨(30623 / 34650), (36659 / 39600), 7, 5, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(132929 / 39600), (34061 / 9900), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(12961 / 3960), (57551 / 17325), 4, 2, 0, false⟩, ⟨(57551 / 17325), (265849 / 79200), 8, 1, 0, false⟩, ⟨(12961 / 3960), (57551 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(3827 / 1200), (25921 / 7920), 4, 2, 0, false⟩, ⟨(3827 / 1200), (25921 / 7920), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(36469 / 11550), (22961 / 7200), 4, 2, 0, false⟩, ⟨(30743 / 9900), (36469 / 11550), 9, 1, 1, false⟩, ⟨(36469 / 11550), (22961 / 7200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(51529 / 19800), (10041 / 3850), 6, 2, 0, false⟩, ⟨(10041 / 3850), (27667 / 10395), 2, 3, 0, false⟩, ⟨(51529 / 19800), (30623 / 11550), 6, 2, 1, false⟩, ⟨(30623 / 11550), (212737 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(1607 / 660), (199459 / 79200), 6, 2, 0, false⟩, ⟨(1607 / 660), (84479 / 34650), 3, 3, 1, false⟩, ⟨(84479 / 34650), (199459 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(93101 / 39600), (55507 / 23100), 10, 1, 0, false⟩, ⟨(55507 / 23100), (9641 / 3960), 6, 2, 0, false⟩, ⟨(163307 / 69300), (9641 / 3960), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(12751 / 6600), (30123 / 15400), 8, 2, 0, false⟩, ⟨(30123 / 15400), (27667 / 13860), 2, 4, 0, false⟩, ⟨(27667 / 13860), (6385 / 3168), 10, 1, 0, false⟩, ⟨(12751 / 6600), (30123 / 15400), 5, 3, 1, false⟩, ⟨(30123 / 15400), (27667 / 13860), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(22183 / 13200), (34927 / 19800), 6, 3, 0, false⟩, ⟨(22183 / 13200), (34927 / 19800), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(6323 / 3960), (27667 / 17325), 2, 5, 0, false⟩, ⟨(27667 / 17325), (57551 / 34650), 4, 4, 0, false⟩, ⟨(57551 / 34650), (133069 / 79200), 6, 3, 0, false⟩, ⟨(6323 / 3960), (57551 / 34650), 4, 4, 1, false⟩, ⟨(57551 / 34650), (133069 / 79200), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(132929 / 39600), (74761 / 19800), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(132929 / 39600), (58481 / 15840), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 9, 39, 39, 39]), .basic (.window [30, 30, 30, 30, 38, 38, 39, 39])]
  weight := ![(6 / 7), (13 / 7), (13 / 7), (13 / 7), (13 / 7), 2, 1, 1, 1, 1, 1, 1, (3 / 7), (3 / 7), (5 / 7), (20 / 7), 1, (6 / 7), (20 / 7), (6 / 7), 1, 2, 1, 1, 1, 1, (6 / 7), 1, (3 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (3319 / 4950)
  high := (2213 / 3300)

theorem sixPhase088_verified : sixPhase088.Verified ((22008269 / 23284800) : ℚ) := by
  exact (show sixPhase088.FastVerified ((22008269 / 23284800) : ℚ) from by decide +kernel).toVerified

theorem sixPhase088_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((3319 / 4950) : ℚ) : ℝ)≤A) (hr : A≤(((2213 / 3300) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase088_verified hl hr p src prof mono hzero).trans
    (show (((22008269 / 23284800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase088, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase089 : SixPhaseCertificate 31 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 7 ![⟨(66679 / 79200), (27112 / 31185), 6, 6, 0, false⟩, ⟨(27112 / 31185), (55337 / 62370), 2, 9, 0, false⟩, ⟨(55337 / 62370), (21884 / 24255), 8, 4, 0, false⟩, ⟨(21884 / 24255), (458 / 495), 4, 7, 0, false⟩, ⟨(66679 / 79200), (413951 / 485100), 5, 7, 1, false⟩, ⟨(413951 / 485100), (183739 / 207900), 6, 6, 1, false⟩, ⟨(183739 / 207900), (458 / 495), 7, 5, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(265849 / 79200), (1703 / 495), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(25921 / 7920), (57553 / 17325), 4, 2, 0, false⟩, ⟨(57553 / 17325), (3323 / 990), 8, 1, 0, false⟩, ⟨(25921 / 7920), (57553 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22961 / 7200), (36 / 11), 4, 2, 0, false⟩, ⟨(22961 / 7200), (36 / 11), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(10942 / 3465), (287 / 90), 4, 2, 0, false⟩, ⟨(61483 / 19800), (10942 / 3465), 9, 1, 1, false⟩, ⟨(10942 / 3465), (287 / 90), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(103049 / 39600), (27112 / 10395), 6, 2, 0, false⟩, ⟨(27112 / 10395), (55337 / 20790), 2, 3, 0, false⟩, ⟨(103049 / 39600), (183739 / 69300), 6, 2, 1, false⟩, ⟨(183739 / 69300), (2659 / 990), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(9641 / 3960), (277 / 110), 6, 2, 0, false⟩, ⟨(9641 / 3960), (506897 / 207900), 3, 3, 1, false⟩, ⟨(506897 / 207900), (277 / 110), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(186181 / 79200), (2776 / 1155), 10, 1, 0, false⟩, ⟨(2776 / 1155), (241 / 99), 6, 2, 0, false⟩, ⟨(2722 / 1155), (241 / 99), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76493 / 39600), (6778 / 3465), 8, 2, 0, false⟩, ⟨(6778 / 3465), (55337 / 27720), 2, 4, 0, false⟩, ⟨(55337 / 27720), (133 / 66), 10, 1, 0, false⟩, ⟨(76493 / 39600), (6778 / 3465), 5, 3, 1, false⟩, ⟨(6778 / 3465), (55337 / 27720), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(133069 / 79200), (97 / 55), 6, 3, 0, false⟩, ⟨(133069 / 79200), (97 / 55), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(12643 / 7920), (55337 / 34650), 2, 5, 0, false⟩, ⟨(55337 / 34650), (57553 / 34650), 4, 4, 0, false⟩, ⟨(57553 / 34650), (1663 / 990), 6, 3, 0, false⟩, ⟨(12643 / 7920), (57553 / 34650), 4, 4, 1, false⟩, ⟨(57553 / 34650), (1663 / 990), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(265849 / 79200), (623 / 165), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(265849 / 79200), (731 / 198), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 9, 39, 39, 39]), .basic (.window [30, 30, 30, 30, 38, 38, 39, 39])]
  weight := ![(6 / 7), (13 / 7), (13 / 7), (13 / 7), (13 / 7), 2, 1, 1, 1, 1, 1, 1, (3 / 7), (3 / 7), (5 / 7), (20 / 7), 1, (6 / 7), (20 / 7), (6 / 7), 1, 2, 1, 1, 1, 1, (6 / 7), 1, (3 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2213 / 3300)
  high := (332 / 495)

theorem sixPhase089_verified : sixPhase089.Verified ((21969281 / 23284800) : ℚ) := by
  exact (show sixPhase089.FastVerified ((21969281 / 23284800) : ℚ) from by decide +kernel).toVerified

theorem sixPhase089_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2213 / 3300) : ℚ) : ℝ)≤A) (hr : A≤(((332 / 495) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase089_verified hl hr p src prof mono hzero).trans
    (show (((21969281 / 23284800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase089, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
