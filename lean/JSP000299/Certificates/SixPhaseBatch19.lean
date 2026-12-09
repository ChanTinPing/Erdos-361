import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase095 : SixPhaseCertificate 19 41 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .reduced 8 1 4 (by decide) 1 ![⟨(53159 / 15840), (17027 / 4950), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(4591 / 1440), (4319 / 1320), 4, 2, 0, false⟩, ⟨(4591 / 1440), (4319 / 1320), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(20599 / 7920), (135599 / 51975), 6, 2, 0, false⟩, ⟨(135599 / 51975), (11071 / 4158), 2, 3, 0, false⟩, ⟨(20599 / 7920), (36749 / 13860), 6, 2, 1, false⟩, ⟨(36749 / 13860), (106309 / 39600), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(1927 / 792), (33221 / 13200), 6, 2, 0, false⟩, ⟨(1927 / 792), (101407 / 41580), 3, 3, 1, false⟩, ⟨(101407 / 41580), (33221 / 13200), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(15283 / 7920), (135599 / 69300), 8, 2, 0, false⟩, ⟨(135599 / 69300), (11071 / 5544), 2, 4, 0, false⟩, ⟨(11071 / 5544), (1063 / 528), 10, 1, 0, false⟩, ⟨(15283 / 7920), (135599 / 69300), 5, 3, 1, false⟩, ⟨(135599 / 69300), (11071 / 5544), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(26579 / 15840), (5813 / 3300), 6, 3, 0, false⟩, ⟨(26579 / 15840), (5813 / 3300), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(2525 / 1584), (11071 / 6930), 2, 5, 0, false⟩, ⟨(11071 / 6930), (11513 / 6930), 4, 4, 0, false⟩, ⟨(11513 / 6930), (66433 / 39600), 6, 3, 0, false⟩, ⟨(2525 / 1584), (11513 / 6930), 4, 4, 1, false⟩, ⟨(11513 / 6930), (66433 / 39600), 8, 2, 1, false⟩], .early 40, .basic (.sublevel [29, 30] 10), .basic (.window [0, 0, 28]), .basic (.sublevel [37, 38] 26), .basic (.window [8, 9, 11]), .basic (.window [17, 20, 20, 20])]
  weight := ![(1 / 2), 1, (3 / 4), (3 / 4), (1 / 2), (1 / 2), 1, (3 / 2), (3 / 4), (3 / 2), (1 / 4), 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (443 / 660)
  high := (3323 / 4950)

theorem sixPhase095_verified : sixPhase095.Verified ((1036459 / 1108800) : ℚ) := by
  exact (show sixPhase095.FastVerified ((1036459 / 1108800) : ℚ) from by decide +kernel).toVerified

theorem sixPhase095_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((443 / 660) : ℚ) : ℝ)≤A) (hr : A≤(((3323 / 4950) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase095_verified hl hr p src prof mono hzero).trans
    (show (((1036459 / 1108800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase095, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase096 : SixPhaseCertificate 19 41 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .reduced 8 1 4 (by decide) 1 ![⟨(132893 / 39600), (11351 / 3300), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(11477 / 3600), (25913 / 7920), 4, 2, 0, false⟩, ⟨(11477 / 3600), (25913 / 7920), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(51493 / 19800), (271211 / 103950), 6, 2, 0, false⟩, ⟨(271211 / 103950), (27679 / 10395), 2, 3, 0, false⟩, ⟨(51493 / 19800), (91873 / 34650), 6, 2, 1, false⟩, ⟨(91873 / 34650), (70867 / 26400), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(4817 / 1980), (199307 / 79200), 6, 2, 0, false⟩, ⟨(4817 / 1980), (253529 / 103950), 3, 3, 1, false⟩, ⟨(253529 / 103950), (199307 / 79200), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(38201 / 19800), (271211 / 138600), 8, 2, 0, false⟩, ⟨(271211 / 138600), (27679 / 13860), 2, 4, 0, false⟩, ⟨(27679 / 13860), (6377 / 3168), 10, 1, 0, false⟩, ⟨(38201 / 19800), (271211 / 138600), 5, 3, 1, false⟩, ⟨(271211 / 138600), (27679 / 13860), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(66433 / 39600), (34871 / 19800), 6, 3, 0, false⟩, ⟨(66433 / 39600), (34871 / 19800), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(6311 / 3960), (27679 / 17325), 2, 5, 0, false⟩, ⟨(27679 / 17325), (19189 / 11550), 4, 4, 0, false⟩, ⟨(19189 / 11550), (44279 / 26400), 6, 3, 0, false⟩, ⟨(6311 / 3960), (19189 / 11550), 4, 4, 1, false⟩, ⟨(19189 / 11550), (44279 / 26400), 8, 2, 1, false⟩], .early 40, .basic (.sublevel [29, 30] 10), .basic (.window [0, 0, 28]), .basic (.sublevel [37, 38] 26), .basic (.window [8, 9, 11]), .basic (.window [17, 20, 20, 20])]
  weight := ![(1 / 2), 1, (3 / 4), (3 / 4), (1 / 2), (1 / 2), 1, (3 / 2), (3 / 4), (3 / 2), (1 / 4), 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (3323 / 4950)
  high := (6647 / 9900)

theorem sixPhase096_verified : sixPhase096.Verified ((57559 / 61600) : ℚ) := by
  exact (show sixPhase096.FastVerified ((57559 / 61600) : ℚ) from by decide +kernel).toVerified

theorem sixPhase096_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((3323 / 4950) : ℚ) : ℝ)≤A) (hr : A≤(((6647 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase096_verified hl hr p src prof mono hzero).trans
    (show (((57559 / 61600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase096, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase097 : SixPhaseCertificate 19 41 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .reduced 8 1 4 (by decide) 1 ![⟨(265777 / 79200), (8513 / 2475), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(7651 / 2400), (3239 / 990), 4, 2, 0, false⟩, ⟨(7651 / 2400), (3239 / 990), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(102977 / 39600), (15068 / 5775), 6, 2, 0, false⟩, ⟨(15068 / 5775), (55361 / 20790), 2, 3, 0, false⟩, ⟨(102977 / 39600), (61249 / 23100), 6, 2, 1, false⟩, ⟨(61249 / 23100), (26573 / 9900), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(3211 / 1320), (24911 / 9900), 6, 2, 0, false⟩, ⟨(3211 / 1320), (169027 / 69300), 3, 3, 1, false⟩, ⟨(169027 / 69300), (24911 / 9900), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(25463 / 13200), (3767 / 1925), 8, 2, 0, false⟩, ⟨(3767 / 1925), (55361 / 27720), 2, 4, 0, false⟩, ⟨(55361 / 27720), (797 / 396), 10, 1, 0, false⟩, ⟨(25463 / 13200), (3767 / 1925), 5, 3, 1, false⟩, ⟨(3767 / 1925), (55361 / 27720), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(44279 / 26400), (4358 / 2475), 6, 3, 0, false⟩, ⟨(44279 / 26400), (4358 / 2475), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(12619 / 7920), (55361 / 34650), 2, 5, 0, false⟩, ⟨(55361 / 34650), (57569 / 34650), 4, 4, 0, false⟩, ⟨(57569 / 34650), (16601 / 9900), 6, 3, 0, false⟩, ⟨(12619 / 7920), (57569 / 34650), 4, 4, 1, false⟩, ⟨(57569 / 34650), (16601 / 9900), 8, 2, 1, false⟩], .early 40, .basic (.sublevel [29, 30] 10), .basic (.window [0, 0, 28]), .basic (.sublevel [37, 38] 26), .basic (.window [8, 9, 11]), .basic (.window [17, 20, 20, 20])]
  weight := ![(1 / 2), 1, (3 / 4), (3 / 4), (1 / 2), (1 / 2), 1, (3 / 2), (3 / 4), (3 / 2), (1 / 4), 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6647 / 9900)
  high := (554 / 825)

theorem sixPhase097_verified : sixPhase097.Verified ((207133 / 221760) : ℚ) := by
  exact (show sixPhase097.FastVerified ((207133 / 221760) : ℚ) from by decide +kernel).toVerified

theorem sixPhase097_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6647 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((554 / 825) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase097_verified hl hr p src prof mono hzero).trans
    (show (((207133 / 221760) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase097, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase098 : SixPhaseCertificate 19 41 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .reduced 8 1 4 (by decide) 1 ![⟨(33221 / 9900), (34051 / 9900), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(2869 / 900), (2879 / 880), 4, 2, 0, false⟩, ⟨(2869 / 900), (2879 / 880), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(12871 / 4950), (271237 / 103950), 6, 2, 0, false⟩, ⟨(271237 / 103950), (27682 / 10395), 2, 3, 0, false⟩, ⟨(12871 / 4950), (45937 / 17325), 6, 2, 1, false⟩, ⟨(45937 / 17325), (212567 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(1204 / 495), (22141 / 8800), 6, 2, 0, false⟩, ⟨(1204 / 495), (126776 / 51975), 3, 3, 1, false⟩, ⟨(126776 / 51975), (22141 / 8800), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(9547 / 4950), (271237 / 138600), 8, 2, 0, false⟩, ⟨(271237 / 138600), (13841 / 6930), 2, 4, 0, false⟩, ⟨(13841 / 6930), (2125 / 1056), 10, 1, 0, false⟩, ⟨(9547 / 4950), (271237 / 138600), 5, 3, 1, false⟩, ⟨(271237 / 138600), (13841 / 6930), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(16601 / 9900), (3873 / 2200), 6, 3, 0, false⟩, ⟨(16601 / 9900), (3873 / 2200), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(1577 / 990), (27682 / 17325), 2, 5, 0, false⟩, ⟨(27682 / 17325), (57571 / 34650), 4, 4, 0, false⟩, ⟨(57571 / 34650), (132779 / 79200), 6, 3, 0, false⟩, ⟨(1577 / 990), (57571 / 34650), 4, 4, 1, false⟩, ⟨(57571 / 34650), (132779 / 79200), 8, 2, 1, false⟩], .early 40, .basic (.sublevel [29, 30] 10), .basic (.window [0, 0, 28]), .basic (.sublevel [37, 38] 26), .basic (.window [8, 9, 11]), .basic (.window [17, 20, 20, 20])]
  weight := ![(1 / 2), 1, (3 / 4), (3 / 4), (1 / 2), (1 / 2), 1, (3 / 2), (3 / 4), (3 / 2), (1 / 4), 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (554 / 825)
  high := (6649 / 9900)

theorem sixPhase098_verified : sixPhase098.Verified ((258817 / 277200) : ℚ) := by
  exact (show sixPhase098.FastVerified ((258817 / 277200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase098_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((554 / 825) : ℚ) : ℝ)≤A) (hr : A≤(((6649 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase098_verified hl hr p src prof mono hzero).trans
    (show (((258817 / 277200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase098, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase099 : SixPhaseCertificate 19 41 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .reduced 8 1 4 (by decide) 1 ![⟨(265759 / 79200), (227 / 66), 8, 1, 0, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22951 / 7200), (2591 / 792), 4, 2, 0, false⟩, ⟨(22951 / 7200), (2591 / 792), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(102959 / 39600), (775 / 297), 6, 2, 0, false⟩, ⟨(775 / 297), (55367 / 20790), 2, 3, 0, false⟩, ⟨(102959 / 39600), (183749 / 69300), 6, 2, 1, false⟩, ⟨(183749 / 69300), (1417 / 528), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 3 ![⟨(9631 / 3960), (3985 / 1584), 6, 2, 0, false⟩, ⟨(9631 / 3960), (507127 / 207900), 3, 3, 1, false⟩, ⟨(507127 / 207900), (3985 / 1584), 6, 2, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76363 / 39600), (775 / 396), 8, 2, 0, false⟩, ⟨(775 / 396), (55367 / 27720), 2, 4, 0, false⟩, ⟨(55367 / 27720), (3187 / 1584), 10, 1, 0, false⟩, ⟨(76363 / 39600), (775 / 396), 5, 3, 1, false⟩, ⟨(775 / 396), (55367 / 27720), 2, 4, 1, false⟩], .reduced 28 1 2 (by decide) 2 ![⟨(132779 / 79200), (697 / 396), 6, 3, 0, false⟩, ⟨(132779 / 79200), (697 / 396), 8, 2, 1, false⟩], .reduced 29 1 2 (by decide) 5 ![⟨(12613 / 7920), (55367 / 34650), 2, 5, 0, false⟩, ⟨(55367 / 34650), (6397 / 3850), 4, 4, 0, false⟩, ⟨(6397 / 3850), (295 / 176), 6, 3, 0, false⟩, ⟨(12613 / 7920), (6397 / 3850), 4, 4, 1, false⟩, ⟨(6397 / 3850), (295 / 176), 8, 2, 1, false⟩], .early 40, .basic (.sublevel [29, 30] 10), .basic (.window [0, 0, 28]), .basic (.sublevel [37, 38] 26), .basic (.window [8, 9, 11]), .basic (.window [17, 20, 20, 20])]
  weight := ![(1 / 2), 1, (3 / 4), (3 / 4), (1 / 2), (1 / 2), 1, (3 / 2), (3 / 4), (3 / 2), (1 / 4), 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6649 / 9900)
  high := (133 / 198)

theorem sixPhase099_verified : sixPhase099.Verified ((344957 / 369600) : ℚ) := by
  exact (show sixPhase099.FastVerified ((344957 / 369600) : ℚ) from by decide +kernel).toVerified

theorem sixPhase099_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6649 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((133 / 198) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase099_verified hl hr p src prof mono hzero).trans
    (show (((344957 / 369600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase099, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
