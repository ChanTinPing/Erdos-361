import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase030 : SixPhaseCertificate 18 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(13 / 18), (413552 / 571725), 2, 11, 0, true⟩, ⟨(413552 / 571725), (504407 / 693000), 3, 10, 0, true⟩, ⟨(504407 / 693000), (686117 / 935550), 4, 9, 0, true⟩, ⟨(686117 / 935550), (1231247 / 1663200), 5, 8, 0, true⟩, ⟨(1231247 / 1663200), (2019 / 2695), 6, 7, 0, true⟩, ⟨(2019 / 2695), (949273 / 1247400), 7, 6, 0, true⟩, ⟨(949273 / 1247400), (404143 / 519750), 8, 5, 0, true⟩, ⟨(404143 / 519750), (24931 / 31500), 9, 4, 0, true⟩, ⟨(24931 / 31500), (206776 / 259875), 2, 10, 0, true⟩, ⟨(206776 / 259875), (15131 / 18900), 9, 4, 0, true⟩, ⟨(15131 / 18900), (5797 / 7200), 3, 9, 0, true⟩, ⟨(13 / 18), (413552 / 571725), 2, 11, 1, true⟩, ⟨(413552 / 571725), (504407 / 693000), 3, 10, 1, true⟩, ⟨(504407 / 693000), (686117 / 935550), 4, 9, 1, true⟩, ⟨(686117 / 935550), (1231247 / 1663200), 5, 8, 1, true⟩, ⟨(1231247 / 1663200), (2019 / 2695), 6, 7, 1, true⟩, ⟨(2019 / 2695), (949273 / 1247400), 7, 6, 1, true⟩, ⟨(949273 / 1247400), (404143 / 519750), 8, 5, 1, true⟩, ⟨(404143 / 519750), (24931 / 31500), 9, 4, 1, true⟩, ⟨(24931 / 31500), (206776 / 259875), 2, 10, 1, true⟩, ⟨(206776 / 259875), (15131 / 18900), 9, 4, 1, true⟩, ⟨(15131 / 18900), (5797 / 7200), 3, 9, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(117 / 40), (1231247 / 415800), 5, 2, 0, true⟩, ⟨(1231247 / 415800), (64997 / 21600), 9, 1, 0, true⟩, ⟨(117 / 40), (1231247 / 415800), 5, 2, 1, true⟩, ⟨(1231247 / 415800), (64997 / 21600), 9, 1, 1, true⟩], .reduced 17 1 3 (by decide) 4 ![⟨(931 / 360), (2019 / 770), 6, 2, 0, true⟩, ⟨(24931 / 9450), (413552 / 155925), 2, 3, 0, true⟩, ⟨(931 / 360), (2019 / 770), 6, 2, 1, true⟩, ⟨(24931 / 9450), (413552 / 155925), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(1801 / 720), (131578 / 51975), 10, 1, 0, true⟩, ⟨(1777 / 700), (9307 / 3600), 6, 2, 0, true⟩, ⟨(1801 / 720), (131578 / 51975), 10, 1, 1, true⟩, ⟨(1777 / 700), (9307 / 3600), 6, 2, 1, true⟩], .reduced 30 1 2 (by decide) 4 ![⟨(1069 / 720), (949273 / 623700), 7, 3, 0, true⟩, ⟨(949273 / 623700), (1129 / 720), 9, 2, 0, true⟩, ⟨(1069 / 720), (949273 / 623700), 7, 3, 1, true⟩, ⟨(949273 / 623700), (1129 / 720), 9, 2, 1, true⟩], .reduced 0 5 5 (by decide) 4 ![⟨(59 / 16), (404143 / 103950), 8, 1, 0, true⟩, ⟨(24931 / 6300), (206776 / 51975), 2, 2, 0, true⟩, ⟨(59 / 16), (404143 / 103950), 8, 1, 1, true⟩, ⟨(24931 / 6300), (206776 / 51975), 2, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(59 / 16), (27769 / 7200), 8, 1, 0, true⟩, ⟨(59 / 16), (27769 / 7200), 8, 1, 1, true⟩], .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (6 / 13), 2, 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (61 / 90)
  high := (1831 / 2700)

theorem sixPhase030_verified : sixPhase030.Verified ((63308027 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase030_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((61 / 90) : ℚ) : ℝ)≤A) (hr : A≤(((1831 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase030_verified hl hr p src prof mono hzero).trans
    (show (((63308027 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase030, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase031 : SixPhaseCertificate 18 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(389 / 540), (413494 / 571725), 2, 11, 0, true⟩, ⟨(413494 / 571725), (63038 / 86625), 3, 10, 0, true⟩, ⟨(63038 / 86625), (10393 / 14175), 4, 9, 0, false⟩, ⟨(10393 / 14175), (111899 / 151200), 5, 8, 0, false⟩, ⟨(111899 / 151200), (49541 / 66150), 6, 7, 0, false⟩, ⟨(49541 / 66150), (213 / 280), 7, 6, 0, false⟩, ⟨(213 / 280), (18362 / 23625), 8, 5, 0, false⟩, ⟨(18362 / 23625), (6233 / 7875), 9, 4, 0, false⟩, ⟨(6233 / 7875), (206747 / 259875), 2, 10, 0, true⟩, ⟨(206747 / 259875), (1261 / 1575), 9, 4, 0, false⟩, ⟨(1261 / 1575), (241 / 300), 3, 9, 0, true⟩, ⟨(389 / 540), (413494 / 571725), 2, 11, 1, true⟩, ⟨(413494 / 571725), (63038 / 86625), 3, 10, 1, true⟩, ⟨(63038 / 86625), (10393 / 14175), 4, 9, 1, false⟩, ⟨(10393 / 14175), (111899 / 151200), 5, 8, 1, false⟩, ⟨(111899 / 151200), (49541 / 66150), 6, 7, 1, false⟩, ⟨(49541 / 66150), (213 / 280), 7, 6, 1, false⟩, ⟨(213 / 280), (18362 / 23625), 8, 5, 1, false⟩, ⟨(18362 / 23625), (6233 / 7875), 9, 4, 1, false⟩, ⟨(6233 / 7875), (206747 / 259875), 2, 10, 1, true⟩, ⟨(206747 / 259875), (1261 / 1575), 9, 4, 1, false⟩, ⟨(1261 / 1575), (241 / 300), 3, 9, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(31583 / 10800), (111899 / 37800), 5, 2, 0, false⟩, ⟨(111899 / 37800), (8123 / 2700), 9, 1, 0, false⟩, ⟨(31583 / 10800), (111899 / 37800), 5, 2, 1, false⟩, ⟨(111899 / 37800), (8123 / 2700), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9307 / 3600), (49541 / 18900), 6, 2, 0, false⟩, ⟨(12466 / 4725), (413494 / 155925), 2, 3, 0, true⟩, ⟨(9307 / 3600), (49541 / 18900), 6, 2, 1, false⟩, ⟨(12466 / 4725), (413494 / 155925), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(54011 / 21600), (1328 / 525), 10, 1, 0, false⟩, ⟨(1333 / 525), (1163 / 450), 6, 2, 0, false⟩, ⟨(54011 / 21600), (1328 / 525), 10, 1, 1, false⟩, ⟨(1333 / 525), (1163 / 450), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 4 ![⟨(32039 / 21600), (213 / 140), 7, 3, 0, false⟩, ⟨(213 / 140), (47 / 30), 9, 2, 0, false⟩, ⟨(32039 / 21600), (213 / 140), 7, 3, 1, false⟩, ⟨(213 / 140), (47 / 30), 9, 2, 1, false⟩], .reduced 0 5 5 (by decide) 4 ![⟨(15929 / 4320), (18362 / 4725), 8, 1, 0, false⟩, ⟨(6233 / 1575), (206747 / 51975), 2, 2, 0, true⟩, ⟨(15929 / 4320), (18362 / 4725), 8, 1, 1, false⟩, ⟨(6233 / 1575), (206747 / 51975), 2, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15929 / 4320), (1157 / 300), 8, 1, 0, false⟩, ⟨(15929 / 4320), (1157 / 300), 8, 1, 1, false⟩], .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (6 / 13), 2, 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1831 / 2700)
  high := (458 / 675)

theorem sixPhase031_verified : sixPhase031.Verified ((63467611 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase031_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1831 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((458 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase031_verified hl hr p src prof mono hzero).trans
    (show (((63467611 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase031, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase032 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 30 31), .basic (.span 40), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(8311 / 11550), (1504 / 2079), 2, 11, 0, false⟩, ⟨(1504 / 2079), (17197 / 23625), 3, 10, 0, false⟩, ⟨(17197 / 23625), (10396 / 14175), 4, 9, 0, false⟩, ⟨(10396 / 14175), (13991 / 18900), 5, 8, 0, false⟩, ⟨(13991 / 18900), (24776 / 33075), 6, 7, 0, false⟩, ⟨(24776 / 33075), (719 / 945), 7, 6, 0, false⟩, ⟨(719 / 945), (18364 / 23625), 8, 5, 0, false⟩, ⟨(18364 / 23625), (8311 / 10500), 9, 4, 0, false⟩, ⟨(8311 / 10500), (752 / 945), 2, 10, 0, false⟩, ⟨(752 / 945), (15133 / 18900), 9, 4, 0, false⟩, ⟨(15133 / 18900), (5771 / 7200), 3, 9, 0, false⟩, ⟨(8311 / 11550), (1504 / 2079), 2, 11, 1, false⟩, ⟨(1504 / 2079), (17197 / 23625), 3, 10, 1, false⟩, ⟨(17197 / 23625), (10396 / 14175), 4, 9, 1, false⟩, ⟨(10396 / 14175), (13991 / 18900), 5, 8, 1, false⟩, ⟨(13991 / 18900), (24776 / 33075), 6, 7, 1, false⟩, ⟨(24776 / 33075), (719 / 945), 7, 6, 1, false⟩, ⟨(719 / 945), (18364 / 23625), 8, 5, 1, false⟩, ⟨(18364 / 23625), (8311 / 10500), 9, 4, 1, false⟩, ⟨(8311 / 10500), (752 / 945), 2, 10, 1, false⟩, ⟨(752 / 945), (15133 / 18900), 9, 4, 1, false⟩, ⟨(15133 / 18900), (5771 / 7200), 3, 9, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(3947 / 1350), (13991 / 4725), 5, 2, 0, false⟩, ⟨(13991 / 4725), (7219 / 2400), 9, 1, 0, false⟩, ⟨(3947 / 1350), (13991 / 4725), 5, 2, 1, false⟩, ⟨(13991 / 4725), (7219 / 2400), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(1163 / 450), (12388 / 4725), 6, 2, 0, false⟩, ⟨(8311 / 3150), (1504 / 567), 2, 3, 0, false⟩, ⟨(1163 / 450), (12388 / 4725), 6, 2, 1, false⟩, ⟨(8311 / 3150), (1504 / 567), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(6749 / 2700), (7967 / 3150), 10, 1, 0, false⟩, ⟨(5333 / 2100), (9301 / 3600), 6, 2, 0, false⟩, ⟨(6749 / 2700), (7967 / 3150), 10, 1, 1, false⟩, ⟨(5333 / 2100), (9301 / 3600), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 4 ![⟨(4001 / 2700), (1438 / 945), 7, 3, 0, false⟩, ⟨(1438 / 945), (1127 / 720), 9, 2, 0, false⟩, ⟨(4001 / 2700), (1438 / 945), 7, 3, 1, false⟩, ⟨(1438 / 945), (1127 / 720), 9, 2, 1, false⟩], .reduced 1 4 5 (by decide) 4 ![⟨(1991 / 540), (18364 / 4725), 8, 1, 0, false⟩, ⟨(8311 / 2100), (752 / 189), 2, 2, 0, false⟩, ⟨(1991 / 540), (18364 / 4725), 8, 1, 1, false⟩, ⟨(8311 / 2100), (752 / 189), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(1991 / 540), (27767 / 7200), 8, 1, 0, false⟩, ⟨(1991 / 540), (27767 / 7200), 8, 1, 1, false⟩], .basic (.sublevel [30, 31] 12), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (6 / 13), (6 / 13), (1 / 13), (1 / 65), (129 / 65), 1, 1, 1, (7 / 13), (7 / 13), 1, (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (458 / 675)
  high := (611 / 900)

theorem sixPhase032_verified : sixPhase032.Verified ((824657543 / 843242400) : ℚ) := by
  decide +kernel

theorem sixPhase032_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((458 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((611 / 900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase032_verified hl hr p src prof mono hzero).trans
    (show (((824657543 / 843242400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase032, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase033 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.span 40), .reduced 39 1 1 (by decide) 20 ![⟨(1781 / 2475), (1003 / 1386), 2, 11, 0, false⟩, ⟨(1003 / 1386), (5097 / 7000), 3, 10, 0, false⟩, ⟨(5097 / 7000), (10399 / 14175), 4, 9, 0, false⟩, ⟨(10399 / 14175), (37319 / 50400), 5, 8, 0, false⟩, ⟨(37319 / 50400), (5507 / 7350), 6, 7, 0, false⟩, ⟨(5507 / 7350), (5753 / 7560), 7, 6, 0, false⟩, ⟨(5753 / 7560), (6122 / 7875), 8, 5, 0, false⟩, ⟨(6122 / 7875), (1781 / 2250), 9, 4, 0, false⟩, ⟨(1781 / 2250), (1003 / 1260), 2, 10, 0, false⟩, ⟨(1003 / 1260), (2879 / 3600), 9, 4, 0, false⟩, ⟨(1781 / 2475), (1003 / 1386), 2, 11, 1, false⟩, ⟨(1003 / 1386), (5097 / 7000), 3, 10, 1, false⟩, ⟨(5097 / 7000), (10399 / 14175), 4, 9, 1, false⟩, ⟨(10399 / 14175), (37319 / 50400), 5, 8, 1, false⟩, ⟨(37319 / 50400), (5507 / 7350), 6, 7, 1, false⟩, ⟨(5507 / 7350), (5753 / 7560), 7, 6, 1, false⟩, ⟨(5753 / 7560), (6122 / 7875), 8, 5, 1, false⟩, ⟨(6122 / 7875), (1781 / 2250), 9, 4, 1, false⟩, ⟨(1781 / 2250), (1003 / 1260), 2, 10, 1, false⟩, ⟨(1003 / 1260), (2879 / 3600), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(10523 / 3600), (37319 / 12600), 5, 2, 0, false⟩, ⟨(37319 / 12600), (32479 / 10800), 9, 1, 0, false⟩, ⟨(10523 / 3600), (37319 / 12600), 5, 2, 1, false⟩, ⟨(37319 / 12600), (32479 / 10800), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9301 / 3600), (5507 / 2100), 6, 2, 0, false⟩, ⟨(1781 / 675), (1003 / 378), 2, 3, 0, false⟩, ⟨(9301 / 3600), (5507 / 2100), 6, 2, 1, false⟩, ⟨(1781 / 675), (1003 / 378), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(1999 / 800), (569 / 225), 10, 1, 0, false⟩, ⟨(127 / 50), (4649 / 1800), 6, 2, 0, false⟩, ⟨(1999 / 800), (569 / 225), 10, 1, 1, false⟩, ⟨(127 / 50), (4649 / 1800), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(3553 / 2400), (37319 / 25200), 5, 4, 0, false⟩, ⟨(37319 / 25200), (5753 / 3780), 7, 3, 0, false⟩, ⟨(5753 / 3780), (563 / 360), 9, 2, 0, false⟩, ⟨(3553 / 2400), (37319 / 25200), 5, 4, 1, false⟩, ⟨(37319 / 25200), (5753 / 3780), 7, 3, 1, false⟩, ⟨(5753 / 3780), (563 / 360), 9, 2, 1, false⟩], .early 40, .reduced 0 2 5 (by decide) 2 ![⟨(1781 / 450), (1003 / 252), 2, 2, 0, false⟩, ⟨(1781 / 450), (1003 / 252), 2, 2, 1, false⟩], .reduced 2 3 5 (by decide) 2 ![⟨(5309 / 1440), (6122 / 1575), 8, 1, 0, false⟩, ⟨(5309 / 1440), (6122 / 1575), 8, 1, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(5309 / 1440), (13883 / 3600), 8, 1, 0, false⟩, ⟨(5309 / 1440), (13883 / 3600), 8, 1, 1, false⟩], .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (6 / 13), (9 / 26), 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (611 / 900)
  high := (917 / 1350)

theorem sixPhase033_verified : sixPhase033.Verified ((21091673 / 21621600) : ℚ) := by
  decide +kernel

theorem sixPhase033_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((611 / 900) : ℚ) : ℝ)≤A) (hr : A≤(((917 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase033_verified hl hr p src prof mono hzero).trans
    (show (((21091673 / 21621600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase033, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase034 : SixPhaseCertificate 19 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.span 40), .reduced 39 1 1 (by decide) 20 ![⟨(4987 / 6930), (215 / 297), 2, 11, 0, false⟩, ⟨(215 / 297), (9833 / 13500), 3, 10, 0, false⟩, ⟨(9833 / 13500), (1486 / 2025), 4, 9, 0, false⟩, ⟨(1486 / 2025), (7999 / 10800), 5, 8, 0, false⟩, ⟨(7999 / 10800), (3541 / 4725), 6, 7, 0, false⟩, ⟨(3541 / 4725), (137 / 180), 7, 6, 0, false⟩, ⟨(137 / 180), (2624 / 3375), 8, 5, 0, false⟩, ⟨(2624 / 3375), (4987 / 6300), 9, 4, 0, false⟩, ⟨(4987 / 6300), (43 / 54), 2, 10, 0, false⟩, ⟨(43 / 54), (383 / 480), 9, 4, 0, false⟩, ⟨(4987 / 6930), (215 / 297), 2, 11, 1, false⟩, ⟨(215 / 297), (9833 / 13500), 3, 10, 1, false⟩, ⟨(9833 / 13500), (1486 / 2025), 4, 9, 1, false⟩, ⟨(1486 / 2025), (7999 / 10800), 5, 8, 1, false⟩, ⟨(7999 / 10800), (3541 / 4725), 6, 7, 1, false⟩, ⟨(3541 / 4725), (137 / 180), 7, 6, 1, false⟩, ⟨(137 / 180), (2624 / 3375), 8, 5, 1, false⟩, ⟨(2624 / 3375), (4987 / 6300), 9, 4, 1, false⟩, ⟨(4987 / 6300), (43 / 54), 2, 10, 1, false⟩, ⟨(43 / 54), (383 / 480), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(15781 / 5400), (7999 / 2700), 5, 2, 0, false⟩, ⟨(7999 / 2700), (12989 / 4320), 9, 1, 0, false⟩, ⟨(15781 / 5400), (7999 / 2700), 5, 2, 1, false⟩, ⟨(7999 / 2700), (12989 / 4320), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(4649 / 1800), (3541 / 1350), 6, 2, 0, false⟩, ⟨(4987 / 1890), (215 / 81), 2, 3, 0, false⟩, ⟨(4649 / 1800), (3541 / 1350), 6, 2, 1, false⟩, ⟨(4987 / 1890), (215 / 81), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(26977 / 10800), (177 / 70), 10, 1, 0, false⟩, ⟨(1067 / 420), (1859 / 720), 6, 2, 0, false⟩, ⟨(26977 / 10800), (177 / 70), 10, 1, 1, false⟩, ⟨(1067 / 420), (1859 / 720), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(15973 / 10800), (7999 / 5400), 5, 4, 0, false⟩, ⟨(7999 / 5400), (137 / 90), 7, 3, 0, false⟩, ⟨(137 / 90), (25 / 16), 9, 2, 0, false⟩, ⟨(15973 / 10800), (7999 / 5400), 5, 4, 1, false⟩, ⟨(7999 / 5400), (137 / 90), 7, 3, 1, false⟩, ⟨(137 / 90), (25 / 16), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(7963 / 2160), (2624 / 675), 8, 1, 0, false⟩, ⟨(4987 / 1260), (215 / 54), 2, 2, 0, false⟩, ⟨(7963 / 2160), (2624 / 675), 8, 1, 1, false⟩, ⟨(4987 / 1260), (215 / 54), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(7963 / 2160), (617 / 160), 8, 1, 0, false⟩, ⟨(7963 / 2160), (617 / 160), 8, 1, 1, false⟩], .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (6 / 13), (9 / 26), 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (917 / 1350)
  high := (367 / 540)

theorem sixPhase034_verified : sixPhase034.Verified ((63041491 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase034_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((917 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((367 / 540) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase034_verified hl hr p src prof mono hzero).trans
    (show (((63041491 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase034, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
