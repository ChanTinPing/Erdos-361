import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase020 : SixPhaseCertificate 25 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(20 / 27), (411959 / 554400), 5, 8, 0, true⟩, ⟨(411959 / 554400), (2029 / 2695), 6, 7, 0, true⟩, ⟨(2029 / 2695), (318481 / 415800), 7, 6, 0, true⟩, ⟨(318481 / 415800), (135871 / 173250), 8, 5, 0, true⟩, ⟨(135871 / 173250), (2769 / 3500), 9, 4, 0, true⟩, ⟨(2769 / 3500), (69022 / 86625), 2, 10, 0, true⟩, ⟨(69022 / 86625), (15121 / 18900), 9, 4, 0, true⟩, ⟨(15121 / 18900), (168479 / 207900), 3, 9, 0, true⟩, ⟨(168479 / 207900), (3407 / 4200), 9, 4, 0, true⟩, ⟨(3407 / 4200), (5927 / 7200), 4, 8, 0, true⟩, ⟨(20 / 27), (411959 / 554400), 5, 8, 1, true⟩, ⟨(411959 / 554400), (2029 / 2695), 6, 7, 1, true⟩, ⟨(2029 / 2695), (318481 / 415800), 7, 6, 1, true⟩, ⟨(318481 / 415800), (135871 / 173250), 8, 5, 1, true⟩, ⟨(135871 / 173250), (2769 / 3500), 9, 4, 1, true⟩, ⟨(2769 / 3500), (69022 / 86625), 2, 10, 1, true⟩, ⟨(69022 / 86625), (15121 / 18900), 9, 4, 1, true⟩, ⟨(15121 / 18900), (168479 / 207900), 3, 9, 1, true⟩, ⟨(168479 / 207900), (3407 / 4200), 9, 4, 1, true⟩, ⟨(3407 / 4200), (5927 / 7200), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(353 / 108), (229349 / 69300), 4, 2, 0, true⟩, ⟨(353 / 108), (229349 / 69300), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(3439 / 1080), (3407 / 1050), 9, 1, 0, true⟩, ⟨(3407 / 1050), (2353 / 720), 4, 2, 0, true⟩, ⟨(3439 / 1080), (3407 / 1050), 9, 1, 1, true⟩, ⟨(3407 / 1050), (2353 / 720), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(2347 / 1080), (229349 / 103950), 4, 3, 0, true⟩, ⟨(229349 / 103950), (8123 / 3600), 7, 2, 0, true⟩, ⟨(2347 / 1080), (229349 / 103950), 4, 3, 1, true⟩, ⟨(229349 / 103950), (8123 / 3600), 7, 2, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(649 / 180), (168479 / 46200), 3, 2, 0, true⟩, ⟨(168479 / 46200), (27779 / 7200), 8, 1, 0, true⟩, ⟨(649 / 180), (168479 / 46200), 3, 2, 1, true⟩, ⟨(168479 / 46200), (27779 / 7200), 8, 1, 1, true⟩], .basic (.sublevel [22, 31] 4), .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [2, 31, 31, 31, 31])]
  weight := ![(6 / 7), (1 / 7), (8 / 7), 1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 1, 2, 1, 1, 1, 1, 1, 1, (1 / 7), (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (91 / 135)
  high := (607 / 900)

theorem sixPhase020_verified : sixPhase020.Verified ((712883 / 720720) : ℚ) := by
  decide +kernel

theorem sixPhase020_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((91 / 135) : ℚ) : ℝ)≤A) (hr : A≤(((607 / 900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase020_verified hl hr p src prof mono hzero).trans
    (show (((712883 / 720720) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase020, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase021 : SixPhaseCertificate 25 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(133 / 180), (617707 / 831600), 5, 8, 0, true⟩, ⟨(617707 / 831600), (2028 / 2695), 6, 7, 0, true⟩, ⟨(2028 / 2695), (477413 / 623700), 7, 6, 0, true⟩, ⟨(477413 / 623700), (203633 / 259875), 8, 5, 0, true⟩, ⟨(203633 / 259875), (12461 / 15750), 9, 4, 0, true⟩, ⟨(12461 / 15750), (207037 / 259875), 2, 10, 0, true⟩, ⟨(207037 / 259875), (7561 / 9450), 9, 4, 0, true⟩, ⟨(7561 / 9450), (252667 / 311850), 3, 9, 0, true⟩, ⟨(252667 / 311850), (112373 / 138600), 9, 4, 0, true⟩, ⟨(112373 / 138600), (5111 / 6300), 10, 3, 0, true⟩, ⟨(5111 / 6300), (2957 / 3600), 4, 8, 0, true⟩, ⟨(133 / 180), (617707 / 831600), 5, 8, 1, true⟩, ⟨(617707 / 831600), (2028 / 2695), 6, 7, 1, true⟩, ⟨(2028 / 2695), (477413 / 623700), 7, 6, 1, true⟩, ⟨(477413 / 623700), (203633 / 259875), 8, 5, 1, true⟩, ⟨(203633 / 259875), (12461 / 15750), 9, 4, 1, true⟩, ⟨(12461 / 15750), (207037 / 259875), 2, 10, 1, true⟩, ⟨(207037 / 259875), (7561 / 9450), 9, 4, 1, true⟩, ⟨(7561 / 9450), (252667 / 311850), 3, 9, 1, true⟩, ⟨(252667 / 311850), (112373 / 138600), 9, 4, 1, true⟩, ⟨(112373 / 138600), (5111 / 6300), 10, 3, 1, true⟩, ⟨(5111 / 6300), (2957 / 3600), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(2353 / 720), (343927 / 103950), 4, 2, 0, true⟩, ⟨(2353 / 720), (343927 / 103950), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(2547 / 800), (112373 / 34650), 9, 1, 0, true⟩, ⟨(5111 / 1575), (3529 / 1080), 4, 2, 0, true⟩, ⟨(2547 / 800), (112373 / 34650), 9, 1, 1, true⟩, ⟨(5111 / 1575), (3529 / 1080), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(3517 / 1200), (617707 / 207900), 5, 2, 0, true⟩, ⟨(617707 / 207900), (32557 / 10800), 9, 1, 0, true⟩, ⟨(3517 / 1200), (617707 / 207900), 5, 2, 1, true⟩, ⟨(617707 / 207900), (32557 / 10800), 9, 1, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(5213 / 2400), (343927 / 155925), 4, 3, 0, true⟩, ⟨(343927 / 155925), (12179 / 5400), 7, 2, 0, true⟩, ⟨(5213 / 2400), (343927 / 155925), 4, 3, 1, true⟩, ⟨(343927 / 155925), (12179 / 5400), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(1771 / 480), (13889 / 3600), 8, 1, 0, true⟩, ⟨(1771 / 480), (13889 / 3600), 8, 1, 1, true⟩], .basic (.sublevel [21, 31] 3), .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [2, 31, 31, 31, 31])]
  weight := ![(6 / 7), (1 / 7), 1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, (1 / 7), (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (607 / 900)
  high := (911 / 1350)

theorem sixPhase021_verified : sixPhase021.Verified ((7149253 / 7207200) : ℚ) := by
  decide +kernel

theorem sixPhase021_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((607 / 900) : ℚ) : ℝ)≤A) (hr : A≤(((911 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase021_verified hl hr p src prof mono hzero).trans
    (show (((7149253 / 7207200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase021, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase022 : SixPhaseCertificate 25 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(199 / 270), (1234951 / 1663200), 5, 8, 0, true⟩, ⟨(1234951 / 1663200), (2027 / 2695), 6, 7, 0, true⟩, ⟨(2027 / 2695), (954209 / 1247400), 7, 6, 0, true⟩, ⟨(954209 / 1247400), (406919 / 519750), 8, 5, 0, true⟩, ⟨(406919 / 519750), (24923 / 31500), 9, 4, 0, true⟩, ⟨(24923 / 31500), (207008 / 259875), 2, 10, 0, true⟩, ⟨(207008 / 259875), (5041 / 6300), 9, 4, 0, true⟩, ⟨(5041 / 6300), (505231 / 623700), 3, 9, 0, true⟩, ⟨(505231 / 623700), (10223 / 12600), 10, 3, 0, true⟩, ⟨(10223 / 12600), (1967 / 2400), 4, 8, 0, true⟩, ⟨(199 / 270), (1234951 / 1663200), 5, 8, 1, true⟩, ⟨(1234951 / 1663200), (2027 / 2695), 6, 7, 1, true⟩, ⟨(2027 / 2695), (954209 / 1247400), 7, 6, 1, true⟩, ⟨(954209 / 1247400), (406919 / 519750), 8, 5, 1, true⟩, ⟨(406919 / 519750), (24923 / 31500), 9, 4, 1, true⟩, ⟨(24923 / 31500), (207008 / 259875), 2, 10, 1, true⟩, ⟨(207008 / 259875), (5041 / 6300), 9, 4, 1, true⟩, ⟨(5041 / 6300), (505231 / 623700), 3, 9, 1, true⟩, ⟨(505231 / 623700), (10223 / 12600), 10, 3, 1, true⟩, ⟨(10223 / 12600), (1967 / 2400), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(3529 / 1080), (687661 / 207900), 4, 2, 0, true⟩, ⟨(3529 / 1080), (687661 / 207900), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(34379 / 10800), (224489 / 69300), 9, 1, 0, true⟩, ⟨(10223 / 3150), (7057 / 2160), 4, 2, 0, true⟩, ⟨(34379 / 10800), (224489 / 69300), 9, 1, 1, true⟩, ⟨(10223 / 3150), (7057 / 2160), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(15823 / 5400), (1234951 / 415800), 5, 2, 0, true⟩, ⟨(1234951 / 415800), (65101 / 21600), 9, 1, 0, true⟩, ⟨(15823 / 5400), (1234951 / 415800), 5, 2, 1, true⟩, ⟨(1234951 / 415800), (65101 / 21600), 9, 1, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(23447 / 10800), (687661 / 311850), 4, 3, 0, true⟩, ⟨(687661 / 311850), (24347 / 10800), 7, 2, 0, true⟩, ⟨(23447 / 10800), (687661 / 311850), 4, 3, 1, true⟩, ⟨(687661 / 311850), (24347 / 10800), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(7969 / 2160), (9259 / 2400), 8, 1, 0, true⟩, ⟨(7969 / 2160), (9259 / 2400), 8, 1, 1, true⟩], .basic (.sublevel [23, 31] 5), .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [2, 31, 31, 31, 31])]
  weight := ![(6 / 7), (1 / 7), (8 / 7), (8 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 2, 1, 1, 1, 1, 1, 1, 1, (1 / 7), (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (911 / 1350)
  high := (1823 / 2700)

theorem sixPhase022_verified : sixPhase022.Verified ((21540007 / 21621600) : ℚ) := by
  decide +kernel

theorem sixPhase022_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((911 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((1823 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase022_verified hl hr p src prof mono hzero).trans
    (show (((21540007 / 21621600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase022, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase023 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(397 / 540), (51437 / 69300), 5, 8, 0, true⟩, ⟨(51437 / 69300), (2026 / 2695), 6, 7, 0, true⟩, ⟨(2026 / 2695), (39733 / 51975), 7, 6, 0, true⟩, ⟨(39733 / 51975), (67762 / 86625), 8, 5, 0, true⟩, ⟨(67762 / 86625), (2077 / 2625), 9, 4, 0, true⟩, ⟨(2077 / 2625), (68993 / 86625), 2, 10, 0, true⟩, ⟨(68993 / 86625), (3781 / 4725), 9, 4, 0, true⟩, ⟨(3781 / 4725), (42094 / 51975), 3, 9, 0, true⟩, ⟨(42094 / 51975), (142 / 175), 10, 3, 0, true⟩, ⟨(142 / 175), (184 / 225), 4, 8, 0, true⟩, ⟨(397 / 540), (51437 / 69300), 5, 8, 1, true⟩, ⟨(51437 / 69300), (2026 / 2695), 6, 7, 1, true⟩, ⟨(2026 / 2695), (39733 / 51975), 7, 6, 1, true⟩, ⟨(39733 / 51975), (67762 / 86625), 8, 5, 1, true⟩, ⟨(67762 / 86625), (2077 / 2625), 9, 4, 1, true⟩, ⟨(2077 / 2625), (68993 / 86625), 2, 10, 1, true⟩, ⟨(68993 / 86625), (3781 / 4725), 9, 4, 1, true⟩, ⟨(3781 / 4725), (42094 / 51975), 3, 9, 1, true⟩, ⟨(42094 / 51975), (142 / 175), 10, 3, 1, true⟩, ⟨(142 / 175), (184 / 225), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 9 1 4 (by decide) 2 ![⟨(7057 / 2160), (57289 / 17325), 4, 2, 0, true⟩, ⟨(7057 / 2160), (57289 / 17325), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(68747 / 21600), (18686 / 5775), 9, 1, 0, true⟩, ⟨(568 / 175), (49 / 15), 4, 2, 0, true⟩, ⟨(68747 / 21600), (18686 / 5775), 9, 1, 1, true⟩, ⟨(568 / 175), (49 / 15), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(31639 / 10800), (51437 / 17325), 5, 2, 0, true⟩, ⟨(51437 / 17325), (226 / 75), 9, 1, 0, true⟩, ⟨(31639 / 10800), (51437 / 17325), 5, 2, 1, true⟩, ⟨(51437 / 17325), (226 / 75), 9, 1, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(46871 / 21600), (114578 / 51975), 4, 3, 0, true⟩, ⟨(114578 / 51975), (169 / 75), 7, 2, 0, true⟩, ⟨(46871 / 21600), (114578 / 51975), 4, 3, 1, true⟩, ⟨(114578 / 51975), (169 / 75), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15937 / 4320), (868 / 225), 8, 1, 0, true⟩, ⟨(15937 / 4320), (868 / 225), 8, 1, 1, true⟩], .basic (.sublevel [23, 31] 5), .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.sublevel [23, 27] 1), .basic (.window [1, 5, 23])]
  weight := ![1, 1, (1 / 13), (1 / 13), (1 / 13), (1 / 13), 2, 1, (8 / 13), (5 / 13), 1, 1, 1, 1, 1, (6 / 13), (5 / 13), (3 / 13), (1 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1823 / 2700)
  high := (152 / 225)

theorem sixPhase023_verified : sixPhase023.Verified ((20669183 / 21621600) : ℚ) := by
  decide +kernel

theorem sixPhase023_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1823 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((152 / 225) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase023_verified hl hr p src prof mono hzero).trans
    (show (((20669183 / 21621600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase023, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase024 : SixPhaseCertificate 28 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 1 2), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(11 / 15), (27491 / 37422), 4, 9, 0, true⟩, ⟨(27491 / 37422), (49361 / 66528), 5, 8, 0, true⟩, ⟨(49361 / 66528), (405 / 539), 6, 7, 0, true⟩, ⟨(405 / 539), (38119 / 49896), 7, 6, 0, true⟩, ⟨(38119 / 49896), (16249 / 20790), 8, 5, 0, true⟩, ⟨(16249 / 20790), (997 / 1260), 9, 4, 0, true⟩, ⟨(997 / 1260), (8278 / 10395), 2, 10, 0, true⟩, ⟨(8278 / 10395), (605 / 756), 9, 4, 0, true⟩, ⟨(605 / 756), (20201 / 24948), 3, 9, 0, true⟩, ⟨(20201 / 24948), (409 / 504), 10, 3, 0, true⟩, ⟨(409 / 504), (235 / 288), 4, 8, 0, true⟩, ⟨(11 / 15), (27491 / 37422), 4, 9, 1, true⟩, ⟨(27491 / 37422), (49361 / 66528), 5, 8, 1, true⟩, ⟨(49361 / 66528), (405 / 539), 6, 7, 1, true⟩, ⟨(405 / 539), (38119 / 49896), 7, 6, 1, true⟩, ⟨(38119 / 49896), (16249 / 20790), 8, 5, 1, true⟩, ⟨(16249 / 20790), (997 / 1260), 9, 4, 1, true⟩, ⟨(997 / 1260), (8278 / 10395), 2, 10, 1, true⟩, ⟨(8278 / 10395), (605 / 756), 9, 4, 1, true⟩, ⟨(605 / 756), (20201 / 24948), 3, 9, 1, true⟩, ⟨(20201 / 24948), (409 / 504), 10, 3, 1, true⟩, ⟨(409 / 504), (235 / 288), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(49 / 15), (27491 / 8316), 4, 2, 0, true⟩, ⟨(49 / 15), (27491 / 8316), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(716 / 225), (8959 / 2772), 9, 1, 0, true⟩, ⟨(409 / 126), (1411 / 432), 4, 2, 0, true⟩, ⟨(716 / 225), (8959 / 2772), 9, 1, 1, true⟩, ⟨(409 / 126), (1411 / 432), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(659 / 225), (49361 / 16632), 5, 2, 0, true⟩, ⟨(49361 / 16632), (2603 / 864), 9, 1, 0, true⟩, ⟨(659 / 225), (49361 / 16632), 5, 2, 1, true⟩, ⟨(49361 / 16632), (2603 / 864), 9, 1, 1, true⟩], .reduced 17 1 3 (by decide) 4 ![⟨(583 / 225), (405 / 154), 6, 2, 0, true⟩, ⟨(997 / 378), (16556 / 6237), 2, 3, 0, true⟩, ⟨(583 / 225), (405 / 154), 6, 2, 1, true⟩, ⟨(997 / 378), (16556 / 6237), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(188 / 75), (71 / 28), 10, 1, 0, true⟩, ⟨(71 / 28), (373 / 144), 6, 2, 0, true⟩, ⟨(188 / 75), (71 / 28), 10, 1, 1, true⟩, ⟨(71 / 28), (373 / 144), 6, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(488 / 225), (27491 / 12474), 4, 3, 0, true⟩, ⟨(27491 / 12474), (973 / 432), 7, 2, 0, true⟩, ⟨(488 / 225), (27491 / 12474), 4, 3, 1, true⟩, ⟨(27491 / 12474), (973 / 432), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(166 / 45), (1111 / 288), 8, 1, 0, true⟩, ⟨(166 / 45), (1111 / 288), 8, 1, 1, true⟩], .basic (.sublevel [20, 31] 2), .basic (.sublevel [23, 31] 5), .basic (.window [0, 5, 23]), .basic (.window [1, 14, 31, 31])]
  weight := ![(3 / 4), (1 / 8), 1, 1, (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (1 / 8), (1 / 8), (1 / 8), 2, 1, 1, (3 / 8), (3 / 8), 1, (5 / 8), (5 / 8), 1, 1, (1 / 8), (1 / 8), (3 / 4), (3 / 8)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (152 / 225)
  high := (73 / 108)

theorem sixPhase024_verified : sixPhase024.Verified ((63164489 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase024_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((152 / 225) : ℚ) : ℝ)≤A) (hr : A≤(((73 / 108) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase024_verified hl hr p src prof mono hzero).trans
    (show (((63164489 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase024, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
