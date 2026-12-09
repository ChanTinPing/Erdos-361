import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase065 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 7 ![⟨(13523 / 15840), (135404 / 155925), 6, 6, 0, false⟩, ⟨(135404 / 155925), (1579 / 1782), 2, 9, 0, false⟩, ⟨(1579 / 1782), (109108 / 121275), 8, 4, 0, false⟩, ⟨(109108 / 121275), (4637 / 4950), 4, 7, 0, false⟩, ⟨(13523 / 15840), (5249 / 5940), 6, 6, 1, false⟩, ⟨(5249 / 5940), (1784 / 1925), 7, 5, 1, false⟩, ⟨(1784 / 1925), (4637 / 4950), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(63797 / 15840), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(5189 / 1584), (1643 / 495), 4, 2, 0, false⟩, ⟨(1643 / 495), (33257 / 9900), 8, 1, 0, false⟩, ⟨(5189 / 1584), (1643 / 495), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(4597 / 1440), (1081 / 330), 4, 2, 0, false⟩, ⟨(4597 / 1440), (1081 / 330), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(20653 / 7920), (1579 / 594), 2, 3, 0, false⟩, ⟨(20653 / 7920), (5249 / 1980), 6, 2, 1, false⟩, ⟨(5249 / 1980), (26641 / 9900), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(1933 / 792), (8329 / 3300), 6, 2, 0, false⟩, ⟨(1933 / 792), (8329 / 3300), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(37337 / 15840), (13802 / 5775), 10, 1, 0, false⟩, ⟨(13802 / 5775), (1208 / 495), 6, 2, 0, false⟩, ⟨(37337 / 15840), (14467 / 5940), 3, 3, 1, false⟩, ⟨(14467 / 5940), (1208 / 495), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(1637 / 720), (23333 / 9900), 10, 1, 0, false⟩, ⟨(4528 / 1925), (23333 / 9900), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(15361 / 7920), (33851 / 17325), 8, 2, 0, false⟩, ⟨(33851 / 17325), (1579 / 792), 2, 4, 0, false⟩, ⟨(1579 / 792), (89 / 44), 10, 1, 0, false⟩, ⟨(15361 / 7920), (33851 / 17325), 5, 3, 1, false⟩, ⟨(33851 / 17325), (1579 / 792), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(2543 / 1584), (1643 / 990), 4, 4, 0, false⟩, ⟨(1643 / 990), (16717 / 9900), 6, 3, 0, false⟩, ⟨(2543 / 1584), (1643 / 990), 4, 4, 1, false⟩, ⟨(1643 / 990), (16717 / 9900), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(53213 / 15840), (67702 / 17325), 8, 1, 0, false⟩, ⟨(67702 / 17325), (1579 / 396), 2, 2, 0, false⟩, ⟨(67702 / 17325), (1579 / 396), 2, 2, 1, false⟩, ⟨(9952 / 2475), (13291 / 3300), 7, 1, 1, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(53213 / 15840), (17869 / 4950), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 1, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (147 / 220)
  high := (1654 / 2475)

theorem sixPhase065_verified : sixPhase065.Verified ((9950573 / 9979200) : ℚ) := by
  exact (show sixPhase065.FastVerified ((9950573 / 9979200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase065_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((147 / 220) : ℚ) : ℝ)≤A) (hr : A≤(((1654 / 2475) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase065_verified hl hr p src prof mono hzero).trans
    (show (((9950573 / 9979200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase065, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase066 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 7 ![⟨(8447 / 9900), (270821 / 311850), 6, 6, 0, false⟩, ⟨(270821 / 311850), (27634 / 31185), 2, 9, 0, false⟩, ⟨(27634 / 31185), (109121 / 121275), 8, 4, 0, false⟩, ⟨(109121 / 121275), (12359 / 13200), 4, 7, 0, false⟩, ⟨(8447 / 9900), (45929 / 51975), 6, 6, 1, false⟩, ⟨(45929 / 51975), (64223 / 69300), 7, 5, 1, false⟩, ⟨(64223 / 69300), (12359 / 13200), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(13291 / 3300), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(1081 / 330), (19169 / 5775), 4, 2, 0, false⟩, ⟨(19169 / 5775), (266047 / 79200), 8, 1, 0, false⟩, ⟨(1081 / 330), (19169 / 5775), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(2873 / 900), (25943 / 7920), 4, 2, 0, false⟩, ⟨(2873 / 900), (25943 / 7920), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(12907 / 4950), (27634 / 10395), 2, 3, 0, false⟩, ⟨(12907 / 4950), (45929 / 17325), 6, 2, 1, false⟩, ⟨(45929 / 17325), (23679 / 8800), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(1208 / 495), (199877 / 79200), 6, 2, 0, false⟩, ⟨(1208 / 495), (199877 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(23333 / 9900), (18407 / 7700), 10, 1, 0, false⟩, ⟨(18407 / 7700), (3221 / 1320), 6, 2, 0, false⟩, ⟨(23333 / 9900), (126592 / 51975), 3, 3, 1, false⟩, ⟨(126592 / 51975), (3221 / 1320), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(341 / 150), (186643 / 79200), 10, 1, 0, false⟩, ⟨(163021 / 69300), (186643 / 79200), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(9599 / 4950), (270821 / 138600), 8, 2, 0, false⟩, ⟨(270821 / 138600), (13817 / 6930), 2, 4, 0, false⟩, ⟨(13817 / 6930), (6407 / 3168), 10, 1, 0, false⟩, ⟨(9599 / 4950), (270821 / 138600), 5, 3, 1, false⟩, ⟨(270821 / 138600), (13817 / 6930), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1589 / 990), (19169 / 11550), 4, 4, 0, false⟩, ⟨(19169 / 11550), (44569 / 26400), 6, 3, 0, false⟩, ⟨(1589 / 990), (19169 / 11550), 4, 4, 1, false⟩, ⟨(19169 / 11550), (44569 / 26400), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(33257 / 9900), (270821 / 69300), 8, 1, 0, false⟩, ⟨(270821 / 69300), (13817 / 3465), 2, 2, 0, false⟩, ⟨(270821 / 69300), (13817 / 3465), 2, 2, 1, false⟩, ⟨(39821 / 9900), (318983 / 79200), 7, 1, 1, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(33257 / 9900), (142949 / 39600), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 1, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1654 / 2475)
  high := (6617 / 9900)

theorem sixPhase066_verified : sixPhase066.Verified ((9937247 / 9979200) : ℚ) := by
  exact (show sixPhase066.FastVerified ((9937247 / 9979200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase066_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1654 / 2475) : ℚ) : ℝ)≤A) (hr : A≤(((6617 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase066_verified hl hr p src prof mono hzero).trans
    (show (((9937247 / 9979200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase066, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase067 : SixPhaseCertificate 27 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 8 ![⟨(67537 / 79200), (45139 / 51975), 6, 6, 0, false⟩, ⟨(45139 / 51975), (55271 / 62370), 2, 9, 0, false⟩, ⟨(55271 / 62370), (12126 / 13475), 8, 4, 0, false⟩, ⟨(12126 / 13475), (18529 / 19800), 4, 7, 0, false⟩, ⟨(67537 / 79200), (413753 / 485100), 5, 7, 1, false⟩, ⟨(413753 / 485100), (20413 / 23100), 6, 6, 1, false⟩, ⟨(20413 / 23100), (32111 / 34650), 7, 5, 1, false⟩, ⟨(32111 / 34650), (18529 / 19800), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(318983 / 79200), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(25943 / 7920), (57509 / 17325), 4, 2, 0, false⟩, ⟨(57509 / 17325), (133019 / 39600), 8, 1, 0, false⟩, ⟨(25943 / 7920), (57509 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(7661 / 2400), (12971 / 3960), 4, 2, 0, false⟩, ⟨(7661 / 2400), (12971 / 3960), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103247 / 39600), (55271 / 20790), 2, 3, 0, false⟩, ⟨(103247 / 39600), (20413 / 7700), 6, 2, 1, false⟩, ⟨(20413 / 7700), (106547 / 39600), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(3221 / 1320), (99929 / 39600), 6, 2, 0, false⟩, ⟨(3221 / 1320), (99929 / 39600), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186643 / 79200), (27617 / 11550), 10, 1, 0, false⟩, ⟨(27617 / 11550), (4831 / 1980), 6, 2, 0, false⟩, ⟨(186643 / 79200), (168797 / 69300), 3, 3, 1, false⟩, ⟨(168797 / 69300), (4831 / 1980), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(8183 / 3600), (93311 / 39600), 10, 1, 0, false⟩, ⟨(81517 / 34650), (93311 / 39600), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(8531 / 4400), (45139 / 23100), 8, 2, 0, false⟩, ⟨(45139 / 23100), (55271 / 27720), 2, 4, 0, false⟩, ⟨(55271 / 27720), (3203 / 1584), 10, 1, 0, false⟩, ⟨(8531 / 4400), (45139 / 23100), 5, 3, 1, false⟩, ⟨(45139 / 23100), (55271 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12709 / 7920), (57509 / 34650), 4, 4, 0, false⟩, ⟨(57509 / 34650), (66839 / 39600), 6, 3, 0, false⟩, ⟨(12709 / 7920), (57509 / 34650), 4, 4, 1, false⟩, ⟨(57509 / 34650), (66839 / 39600), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(266047 / 79200), (45139 / 11550), 8, 1, 0, false⟩, ⟨(45139 / 11550), (55271 / 13860), 2, 2, 0, false⟩, ⟨(45139 / 11550), (55271 / 13860), 2, 2, 1, false⟩, ⟨(2213 / 550), (159491 / 39600), 7, 1, 1, false⟩], .reduced 6 2 5 (by decide) 1 ![⟨(3787 / 1100), (71473 / 19800), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 2, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6617 / 9900)
  high := (1103 / 1650)

theorem sixPhase067_verified : sixPhase067.Verified ((1417703 / 1425600) : ℚ) := by
  exact (show sixPhase067.FastVerified ((1417703 / 1425600) : ℚ) from by decide +kernel).toVerified

theorem sixPhase067_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6617 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((1103 / 1650) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase067_verified hl hr p src prof mono hzero).trans
    (show (((1417703 / 1425600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase067, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase068 : SixPhaseCertificate 27 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 8 ![⟨(33749 / 39600), (270847 / 311850), 6, 6, 0, false⟩, ⟨(270847 / 311850), (27637 / 31185), 2, 9, 0, false⟩, ⟨(27637 / 31185), (109147 / 121275), 8, 4, 0, false⟩, ⟨(109147 / 121275), (37039 / 39600), 4, 7, 0, false⟩, ⟨(33749 / 39600), (206881 / 242550), 5, 7, 1, false⟩, ⟨(206881 / 242550), (91859 / 103950), 6, 6, 1, false⟩, ⟨(91859 / 103950), (21407 / 23100), 7, 5, 1, false⟩, ⟨(21407 / 23100), (37039 / 39600), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(159491 / 39600), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(12971 / 3960), (57511 / 17325), 4, 2, 0, false⟩, ⟨(57511 / 17325), (266029 / 79200), 8, 1, 0, false⟩, ⟨(12971 / 3960), (57511 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(11491 / 3600), (8647 / 2640), 4, 2, 0, false⟩, ⟨(11491 / 3600), (8647 / 2640), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(51619 / 19800), (27637 / 10395), 2, 3, 0, false⟩, ⟨(51619 / 19800), (91859 / 34650), 6, 2, 1, false⟩, ⟨(91859 / 34650), (213077 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(4831 / 1980), (66613 / 26400), 6, 2, 0, false⟩, ⟨(4831 / 1980), (66613 / 26400), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(93311 / 39600), (55247 / 23100), 10, 1, 0, false⟩, ⟨(55247 / 23100), (9661 / 3960), 6, 2, 0, false⟩, ⟨(93311 / 39600), (253207 / 103950), 3, 3, 1, false⟩, ⟨(253207 / 103950), (9661 / 3960), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(4091 / 1800), (186601 / 79200), 10, 1, 0, false⟩, ⟨(54349 / 23100), (186601 / 79200), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(38383 / 19800), (270847 / 138600), 8, 2, 0, false⟩, ⟨(270847 / 138600), (27637 / 13860), 2, 4, 0, false⟩, ⟨(27637 / 13860), (2135 / 1056), 10, 1, 0, false⟩, ⟨(38383 / 19800), (270847 / 138600), 5, 3, 1, false⟩, ⟨(270847 / 138600), (27637 / 13860), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(6353 / 3960), (57511 / 34650), 4, 4, 0, false⟩, ⟨(57511 / 34650), (133649 / 79200), 6, 3, 0, false⟩, ⟨(6353 / 3960), (57511 / 34650), 4, 4, 1, false⟩, ⟨(57511 / 34650), (133649 / 79200), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(133019 / 39600), (270847 / 69300), 8, 1, 0, false⟩, ⟨(270847 / 69300), (27637 / 6930), 2, 2, 0, false⟩, ⟨(270847 / 69300), (27637 / 6930), 2, 2, 1, false⟩, ⟨(39847 / 9900), (106327 / 26400), 7, 1, 1, false⟩], .reduced 6 2 5 (by decide) 1 ![⟨(17041 / 4950), (142943 / 39600), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 2, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1103 / 1650)
  high := (6619 / 9900)

theorem sixPhase068_verified : sixPhase068.Verified ((1982119 / 1995840) : ℚ) := by
  exact (show sixPhase068.FastVerified ((1982119 / 1995840) : ℚ) from by decide +kernel).toVerified

theorem sixPhase068_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1103 / 1650) : ℚ) : ℝ)≤A) (hr : A≤(((6619 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase068_verified hl hr p src prof mono hzero).trans
    (show (((1982119 / 1995840) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase068, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase069 : SixPhaseCertificate 26 42 8 2 where
  rows := ![.basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .reduced 38 1 1 (by decide) 8 ![⟨(67459 / 79200), (27086 / 31185), 6, 6, 0, false⟩, ⟨(27086 / 31185), (55277 / 62370), 2, 9, 0, false⟩, ⟨(55277 / 62370), (21832 / 24255), 8, 4, 0, false⟩, ⟨(21832 / 24255), (617 / 660), 4, 7, 0, false⟩, ⟨(67459 / 79200), (413771 / 485100), 5, 7, 1, false⟩, ⟨(413771 / 485100), (183719 / 207900), 6, 6, 1, false⟩, ⟨(183719 / 207900), (3211 / 3465), 7, 5, 1, false⟩, ⟨(3211 / 3465), (617 / 660), 8, 4, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(106327 / 26400), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(8647 / 2640), (19171 / 5775), 4, 2, 0, false⟩, ⟨(19171 / 5775), (13301 / 3960), 8, 1, 0, false⟩, ⟨(8647 / 2640), (19171 / 5775), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22981 / 7200), (1297 / 396), 4, 2, 0, false⟩, ⟨(22981 / 7200), (1297 / 396), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103229 / 39600), (55277 / 20790), 2, 3, 0, false⟩, ⟨(103229 / 39600), (183719 / 69300), 6, 2, 1, false⟩, ⟨(183719 / 69300), (3551 / 1320), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9661 / 3960), (9991 / 3960), 6, 2, 0, false⟩, ⟨(9661 / 3960), (9991 / 3960), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186601 / 79200), (921 / 385), 10, 1, 0, false⟩, ⟨(921 / 385), (161 / 66), 6, 2, 0, false⟩, ⟨(186601 / 79200), (506437 / 207900), 3, 3, 1, false⟩, ⟨(506437 / 207900), (161 / 66), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(909 / 400), (9329 / 3960), 10, 1, 0, false⟩, ⟨(8153 / 3465), (9329 / 3960), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76753 / 39600), (13543 / 6930), 8, 2, 0, false⟩, ⟨(13543 / 6930), (55277 / 27720), 2, 4, 0, false⟩, ⟨(55277 / 27720), (1601 / 792), 10, 1, 0, false⟩, ⟨(76753 / 39600), (13543 / 6930), 5, 3, 1, false⟩, ⟨(13543 / 6930), (55277 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12703 / 7920), (19171 / 11550), 4, 4, 0, false⟩, ⟨(19171 / 11550), (2227 / 1320), 6, 3, 0, false⟩, ⟨(12703 / 7920), (19171 / 11550), 4, 4, 1, false⟩, ⟨(19171 / 11550), (2227 / 1320), 8, 2, 1, false⟩], .reduced 1 8 5 (by decide) 4 ![⟨(266029 / 79200), (13543 / 3465), 8, 1, 0, false⟩, ⟨(13543 / 3465), (55277 / 13860), 2, 2, 0, false⟩, ⟨(13543 / 3465), (55277 / 13860), 2, 2, 1, false⟩, ⟨(1993 / 495), (15949 / 3960), 7, 1, 1, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(266029 / 79200), (7147 / 1980), 8, 1, 0, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.window [30, 30, 30, 39, 39, 39, 39, 39, 39])]
  weight := ![1, 1, (17 / 12), (19 / 12), 1, 1, 1, 1, 1, 1, 1, 3, 1, (1 / 6), 2, (5 / 6), 2, 2, 1, 1, 1, 1, 1, (1 / 4), (5 / 12), (1 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6619 / 9900)
  high := (331 / 495)

theorem sixPhase069_verified : sixPhase069.Verified ((9897269 / 9979200) : ℚ) := by
  exact (show sixPhase069.FastVerified ((9897269 / 9979200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase069_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6619 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((331 / 495) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase069_verified hl hr p src prof mono hzero).trans
    (show (((9897269 / 9979200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase069, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
