import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase080 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(6703 / 7920), (271003 / 311850), 6, 6, 0, false⟩, ⟨(271003 / 311850), (5531 / 6237), 2, 9, 0, false⟩, ⟨(5531 / 6237), (109303 / 121275), 8, 4, 0, false⟩, ⟨(109303 / 121275), (36811 / 39600), 4, 7, 0, false⟩, ⟨(6703 / 7920), (41387 / 48510), 5, 7, 1, false⟩, ⟨(41387 / 48510), (18373 / 20790), 6, 6, 1, false⟩, ⟨(18373 / 20790), (21403 / 23100), 7, 5, 1, false⟩, ⟨(21403 / 23100), (36811 / 39600), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(151 / 198), (271003 / 346500), 8, 5, 0, false⟩, ⟨(271003 / 346500), (5531 / 6930), 2, 10, 0, false⟩, ⟨(5531 / 6930), (11507 / 13860), 4, 8, 0, false⟩, ⟨(11507 / 13860), (66991 / 79200), 6, 6, 0, false⟩, ⟨(271003 / 346500), (5531 / 6930), 2, 10, 1, false⟩, ⟨(5531 / 6930), (50669 / 62370), 3, 9, 1, false⟩, ⟨(50669 / 62370), (11507 / 13860), 4, 8, 1, false⟩, ⟨(11507 / 13860), (66991 / 79200), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(26593 / 7920), (34069 / 9900), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(2593 / 792), (11507 / 3465), 4, 2, 0, false⟩, ⟨(11507 / 3465), (265921 / 79200), 8, 1, 0, false⟩, ⟨(2593 / 792), (11507 / 3465), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(2297 / 720), (2881 / 880), 4, 2, 0, false⟩, ⟨(2297 / 720), (2881 / 880), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(109303 / 34650), (22969 / 7200), 4, 2, 0, false⟩, ⟨(6151 / 1980), (109303 / 34650), 9, 1, 1, false⟩, ⟨(109303 / 34650), (22969 / 7200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(10313 / 3960), (271003 / 103950), 6, 2, 0, false⟩, ⟨(271003 / 103950), (5531 / 2079), 2, 3, 0, false⟩, ⟨(10313 / 3960), (18373 / 6930), 6, 2, 1, false⟩, ⟨(18373 / 6930), (212873 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(965 / 396), (22179 / 8800), 6, 2, 0, false⟩, ⟨(965 / 396), (50669 / 20790), 3, 3, 1, false⟩, ⟨(50669 / 20790), (22179 / 8800), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(18637 / 7920), (55403 / 23100), 10, 1, 0, false⟩, ⟨(55403 / 23100), (9649 / 3960), 6, 2, 0, false⟩, ⟨(54401 / 23100), (9649 / 3960), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(7661 / 3960), (271003 / 138600), 8, 2, 0, false⟩, ⟨(271003 / 138600), (5531 / 2772), 2, 4, 0, false⟩, ⟨(5531 / 2772), (2131 / 1056), 10, 1, 0, false⟩, ⟨(7661 / 3960), (271003 / 138600), 5, 3, 1, false⟩, ⟨(271003 / 138600), (5531 / 2772), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(13333 / 7920), (3887 / 2200), 6, 3, 0, false⟩, ⟨(13333 / 7920), (3887 / 2200), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1267 / 792), (11507 / 6930), 4, 4, 0, false⟩, ⟨(11507 / 6930), (133301 / 79200), 6, 3, 0, false⟩, ⟨(1267 / 792), (11507 / 6930), 4, 4, 1, false⟩, ⟨(11507 / 6930), (133301 / 79200), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(26593 / 7920), (24923 / 6600), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(26593 / 7920), (58489 / 15840), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [8, 9, 30, 30])]
  weight := ![(1 / 2), (3 / 2), (3 / 2), (3 / 2), (7 / 4), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 1, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (221 / 330)
  high := (6631 / 9900)

theorem sixPhase080_verified : sixPhase080.Verified ((4495607 / 4752000) : ℚ) := by
  exact (show sixPhase080.FastVerified ((4495607 / 4752000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase080_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((221 / 330) : ℚ) : ℝ)≤A) (hr : A≤(((6631 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase080_verified hl hr p src prof mono hzero).trans
    (show (((4495607 / 4752000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase080, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase081 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(66991 / 79200), (135508 / 155925), 6, 6, 0, false⟩, ⟨(135508 / 155925), (55313 / 62370), 2, 9, 0, false⟩, ⟨(55313 / 62370), (109316 / 121275), 8, 4, 0, false⟩, ⟨(109316 / 121275), (511 / 550), 4, 7, 0, false⟩, ⟨(66991 / 79200), (413879 / 485100), 5, 7, 1, false⟩, ⟨(413879 / 485100), (183731 / 207900), 6, 6, 1, false⟩, ⟨(183731 / 207900), (16052 / 17325), 7, 5, 1, false⟩, ⟨(16052 / 17325), (511 / 550), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(503 / 660), (67754 / 86625), 8, 5, 0, false⟩, ⟨(67754 / 86625), (55313 / 69300), 2, 10, 0, false⟩, ⟨(55313 / 69300), (6393 / 7700), 4, 8, 0, false⟩, ⟨(6393 / 7700), (8369 / 9900), 6, 6, 0, false⟩, ⟨(67754 / 86625), (55313 / 69300), 2, 10, 1, false⟩, ⟨(55313 / 69300), (506713 / 623700), 3, 9, 1, false⟩, ⟨(506713 / 623700), (6393 / 7700), 4, 8, 1, false⟩, ⟨(6393 / 7700), (8369 / 9900), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(265921 / 79200), (2839 / 825), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(2881 / 880), (6393 / 1925), 4, 2, 0, false⟩, ⟨(6393 / 1925), (33239 / 9900), 8, 1, 0, false⟩, ⟨(2881 / 880), (6393 / 1925), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22969 / 7200), (3241 / 990), 4, 2, 0, false⟩, ⟨(22969 / 7200), (3241 / 990), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(54658 / 17325), (319 / 100), 4, 2, 0, false⟩, ⟨(61507 / 19800), (54658 / 17325), 9, 1, 1, false⟩, ⟨(54658 / 17325), (319 / 100), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(103121 / 39600), (135508 / 51975), 6, 2, 0, false⟩, ⟨(135508 / 51975), (55313 / 20790), 2, 3, 0, false⟩, ⟨(103121 / 39600), (183731 / 69300), 6, 2, 1, false⟩, ⟨(183731 / 69300), (8869 / 3300), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(9649 / 3960), (24949 / 9900), 6, 2, 0, false⟩, ⟨(9649 / 3960), (506713 / 207900), 3, 3, 1, false⟩, ⟨(506713 / 207900), (24949 / 9900), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(186349 / 79200), (4618 / 1925), 10, 1, 0, false⟩, ⟨(4618 / 1925), (134 / 55), 6, 2, 0, false⟩, ⟨(40804 / 17325), (134 / 55), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76597 / 39600), (33877 / 17325), 8, 2, 0, false⟩, ⟨(33877 / 17325), (55313 / 27720), 2, 4, 0, false⟩, ⟨(55313 / 27720), (799 / 396), 10, 1, 0, false⟩, ⟨(76597 / 39600), (33877 / 17325), 5, 3, 1, false⟩, ⟨(33877 / 17325), (55313 / 27720), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(133301 / 79200), (4372 / 2475), 6, 3, 0, false⟩, ⟨(133301 / 79200), (4372 / 2475), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12667 / 7920), (6393 / 3850), 4, 4, 0, false⟩, ⟨(6393 / 3850), (1851 / 1100), 6, 3, 0, false⟩, ⟨(12667 / 7920), (6393 / 3850), 4, 4, 1, false⟩, ⟨(6393 / 3850), (1851 / 1100), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(265921 / 79200), (9346 / 2475), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(265921 / 79200), (2437 / 660), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [8, 9, 30, 30])]
  weight := ![(1 / 2), (3 / 2), (3 / 2), (3 / 2), (7 / 4), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 1, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6631 / 9900)
  high := (1658 / 2475)

theorem sixPhase081_verified : sixPhase081.Verified ((31417823 / 33264000) : ℚ) := by
  exact (show sixPhase081.FastVerified ((31417823 / 33264000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase081_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6631 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((1658 / 2475) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase081_verified hl hr p src prof mono hzero).trans
    (show (((31417823 / 33264000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase081, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase082 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(8369 / 9900), (8213 / 9450), 6, 6, 0, false⟩, ⟨(8213 / 9450), (27658 / 31185), 2, 9, 0, false⟩, ⟨(27658 / 31185), (3313 / 3675), 8, 4, 0, false⟩, ⟨(3313 / 3675), (3343 / 3600), 4, 7, 0, false⟩, ⟨(8369 / 9900), (103472 / 121275), 5, 7, 1, false⟩, ⟨(103472 / 121275), (15311 / 17325), 6, 6, 1, false⟩, ⟨(15311 / 17325), (5837 / 6300), 7, 5, 1, false⟩, ⟨(5837 / 6300), (3343 / 3600), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(377 / 495), (8213 / 10500), 8, 5, 0, false⟩, ⟨(8213 / 10500), (13829 / 17325), 2, 10, 0, false⟩, ⟨(13829 / 17325), (57539 / 69300), 4, 8, 0, false⟩, ⟨(57539 / 69300), (6083 / 7200), 6, 6, 0, false⟩, ⟨(8213 / 10500), (13829 / 17325), 2, 10, 1, false⟩, ⟨(13829 / 17325), (1564 / 1925), 3, 9, 1, false⟩, ⟨(1564 / 1925), (57539 / 69300), 4, 8, 1, false⟩, ⟨(57539 / 69300), (6083 / 7200), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(33239 / 9900), (3097 / 900), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(3241 / 990), (57539 / 17325), 4, 2, 0, false⟩, ⟨(57539 / 17325), (24173 / 7200), 8, 1, 0, false⟩, ⟨(3241 / 990), (57539 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(319 / 100), (2357 / 720), 4, 2, 0, false⟩, ⟨(319 / 100), (2357 / 720), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(3313 / 1050), (22967 / 7200), 4, 2, 0, false⟩, ⟨(7688 / 2475), (3313 / 1050), 9, 1, 1, false⟩, ⟨(3313 / 1050), (22967 / 7200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(12889 / 4950), (8213 / 3150), 6, 2, 0, false⟩, ⟨(8213 / 3150), (27658 / 10395), 2, 3, 0, false⟩, ⟨(12889 / 4950), (15311 / 5775), 6, 2, 1, false⟩, ⟨(15311 / 5775), (19349 / 7200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(134 / 55), (18143 / 7200), 6, 2, 0, false⟩, ⟨(134 / 55), (4692 / 1925), 3, 3, 1, false⟩, ⟨(4692 / 1925), (18143 / 7200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(23291 / 9900), (5039 / 2100), 10, 1, 0, false⟩, ⟨(5039 / 2100), (877 / 360), 6, 2, 0, false⟩, ⟨(14839 / 6300), (877 / 360), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(3191 / 1650), (8213 / 4200), 8, 2, 0, false⟩, ⟨(8213 / 4200), (13829 / 6930), 2, 4, 0, false⟩, ⟨(13829 / 6930), (581 / 288), 10, 1, 0, false⟩, ⟨(3191 / 1650), (8213 / 4200), 5, 3, 1, false⟩, ⟨(8213 / 4200), (13829 / 6930), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(1851 / 1100), (3179 / 1800), 6, 3, 0, false⟩, ⟨(1851 / 1100), (3179 / 1800), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1583 / 990), (57539 / 34650), 4, 4, 0, false⟩, ⟨(57539 / 34650), (12113 / 7200), 6, 3, 0, false⟩, ⟨(1583 / 990), (57539 / 34650), 4, 4, 1, false⟩, ⟨(57539 / 34650), (12113 / 7200), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(33239 / 9900), (6797 / 1800), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(33239 / 9900), (5317 / 1440), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [8, 9, 30, 30])]
  weight := ![(1 / 2), (3 / 2), (3 / 2), (3 / 2), (7 / 4), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 1, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1658 / 2475)
  high := (67 / 100)

theorem sixPhase082_verified : sixPhase082.Verified ((31366397 / 33264000) : ℚ) := by
  exact (show sixPhase082.FastVerified ((31366397 / 33264000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase082_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1658 / 2475) : ℚ) : ℝ)≤A) (hr : A≤(((67 / 100) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase082_verified hl hr p src prof mono hzero).trans
    (show (((31366397 / 33264000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase082, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase083 : SixPhaseCertificate 22 42 8 2 where
  rows := ![.basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(24173 / 7200), (17033 / 4950), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22967 / 7200), (4321 / 1320), 4, 2, 0, false⟩, ⟨(22967 / 7200), (4321 / 1320), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9373 / 3600), (135521 / 51975), 6, 2, 0, false⟩, ⟨(135521 / 51975), (5029 / 1890), 2, 3, 0, false⟩, ⟨(9373 / 3600), (16703 / 6300), 6, 2, 1, false⟩, ⟨(16703 / 6300), (106411 / 39600), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(877 / 360), (33259 / 13200), 6, 2, 0, false⟩, ⟨(877 / 360), (46069 / 18900), 3, 3, 1, false⟩, ⟨(46069 / 18900), (33259 / 13200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(16937 / 7200), (27721 / 11550), 10, 1, 0, false⟩, ⟨(27721 / 11550), (4823 / 1980), 6, 2, 0, false⟩, ⟨(9069 / 3850), (4823 / 1980), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(6961 / 3600), (135521 / 69300), 8, 2, 0, false⟩, ⟨(135521 / 69300), (5029 / 2520), 2, 4, 0, false⟩, ⟨(5029 / 2520), (355 / 176), 10, 1, 0, false⟩, ⟨(6961 / 3600), (135521 / 69300), 5, 3, 1, false⟩, ⟨(135521 / 69300), (5029 / 2520), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(12113 / 7200), (5827 / 3300), 6, 3, 0, false⟩, ⟨(12113 / 7200), (5827 / 3300), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(1151 / 720), (5231 / 3150), 4, 4, 0, false⟩, ⟨(5231 / 3150), (66607 / 39600), 6, 3, 0, false⟩, ⟨(1151 / 720), (5231 / 3150), 4, 4, 1, false⟩, ⟨(5231 / 3150), (66607 / 39600), 8, 2, 1, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(24173 / 7200), (29243 / 7920), 8, 1, 0, false⟩], .basic (.window [0, 9, 30, 38])]
  weight := ![1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1]
  measured := [0, 8, 16, 24, 32, 40]
  low := (67 / 100)
  high := (3317 / 4950)

theorem sixPhase083_verified : sixPhase083.Verified ((613309 / 665280) : ℚ) := by
  exact (show sixPhase083.FastVerified ((613309 / 665280) : ℚ) from by decide +kernel).toVerified

theorem sixPhase083_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((67 / 100) : ℚ) : ℝ)≤A) (hr : A≤(((3317 / 4950) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase083_verified hl hr p src prof mono hzero).trans
    (show (((613309 / 665280) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase083, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase084 : SixPhaseCertificate 31 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 37 38), .reduced 38 1 1 (by decide) 8 ![⟨(33437 / 39600), (54211 / 62370), 6, 6, 0, false⟩, ⟨(54211 / 62370), (27661 / 31185), 2, 9, 0, false⟩, ⟨(27661 / 31185), (21871 / 24255), 8, 4, 0, false⟩, ⟨(21871 / 24255), (2449 / 2640), 4, 7, 0, false⟩, ⟨(33437 / 39600), (206953 / 242550), 5, 7, 1, false⟩, ⟨(206953 / 242550), (91867 / 103950), 6, 6, 1, false⟩, ⟨(91867 / 103950), (12841 / 13860), 7, 5, 1, false⟩, ⟨(12841 / 13860), (2449 / 2640), 8, 4, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(132947 / 39600), (757 / 220), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(4321 / 1320), (19181 / 5775), 4, 2, 0, false⟩, ⟨(19181 / 5775), (53177 / 15840), 8, 1, 0, false⟩, ⟨(4321 / 1320), (19181 / 5775), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(11483 / 3600), (5185 / 1584), 4, 2, 0, false⟩, ⟨(11483 / 3600), (5185 / 1584), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(21871 / 6930), (1531 / 480), 4, 2, 0, false⟩, ⟨(30749 / 9900), (21871 / 6930), 9, 1, 1, false⟩, ⟨(21871 / 6930), (1531 / 480), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(51547 / 19800), (54211 / 20790), 6, 2, 0, false⟩, ⟨(54211 / 20790), (27661 / 10395), 2, 3, 0, false⟩, ⟨(51547 / 19800), (91867 / 34650), 6, 2, 1, false⟩, ⟨(91867 / 34650), (4729 / 1760), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(4823 / 1980), (39907 / 15840), 6, 2, 0, false⟩, ⟨(4823 / 1980), (253391 / 103950), 3, 3, 1, false⟩, ⟨(253391 / 103950), (39907 / 15840), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 3 ![⟨(93143 / 39600), (3697 / 1540), 10, 1, 0, false⟩, ⟨(3697 / 1540), (643 / 264), 6, 2, 0, false⟩, ⟨(32651 / 13860), (643 / 264), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(38279 / 19800), (54211 / 27720), 8, 2, 0, false⟩, ⟨(54211 / 27720), (27661 / 13860), 2, 4, 0, false⟩, ⟨(27661 / 13860), (6389 / 3168), 10, 1, 0, false⟩, ⟨(38279 / 19800), (54211 / 27720), 5, 3, 1, false⟩, ⟨(54211 / 27720), (27661 / 13860), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(66607 / 39600), (6991 / 3960), 6, 3, 0, false⟩, ⟨(66607 / 39600), (6991 / 3960), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(6329 / 3960), (19181 / 11550), 4, 4, 0, false⟩, ⟨(19181 / 11550), (8879 / 5280), 6, 3, 0, false⟩, ⟨(6329 / 3960), (19181 / 11550), 4, 4, 1, false⟩, ⟨(19181 / 11550), (8879 / 5280), 8, 2, 1, false⟩], .reduced 4 5 5 (by decide) 1 ![⟨(132947 / 39600), (14953 / 3960), 8, 1, 0, false⟩], .reduced 5 4 5 (by decide) 1 ![⟨(132947 / 39600), (3899 / 1056), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [0, 0, 38, 39]), .basic (.window [0, 30, 30, 30, 36]), .basic (.window [30, 30, 30, 30, 30, 37, 38])]
  weight := ![1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, (1 / 9), (1 / 3), 3, 1, 1, 3, 1, 1, 2, 1, 1, (8 / 9), (8 / 9), 1, 1, (1 / 9), (1 / 3), (1 / 9), (1 / 9)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (3317 / 4950)
  high := (1327 / 1980)

theorem sixPhase084_verified : sixPhase084.Verified ((48221 / 50400) : ℚ) := by
  exact (show sixPhase084.FastVerified ((48221 / 50400) : ℚ) from by decide +kernel).toVerified

theorem sixPhase084_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((3317 / 4950) : ℚ) : ℝ)≤A) (hr : A≤(((1327 / 1980) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase084_verified hl hr p src prof mono hzero).trans
    (show (((48221 / 50400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase084, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
