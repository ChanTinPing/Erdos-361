import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase025 : SixPhaseCertificate 27 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(79 / 108), (31231 / 42525), 4, 9, 0, true⟩, ⟨(31231 / 42525), (56071 / 75600), 5, 8, 0, true⟩, ⟨(56071 / 75600), (184 / 245), 6, 7, 0, true⟩, ⟨(184 / 245), (43289 / 56700), 7, 6, 0, true⟩, ⟨(43289 / 56700), (18449 / 23625), 8, 5, 0, true⟩, ⟨(18449 / 23625), (12463 / 15750), 9, 4, 0, true⟩, ⟨(12463 / 15750), (18811 / 23625), 2, 10, 0, true⟩, ⟨(18811 / 23625), (2521 / 3150), 9, 4, 0, true⟩, ⟨(2521 / 3150), (22951 / 28350), 3, 9, 0, true⟩, ⟨(22951 / 28350), (5113 / 6300), 10, 3, 0, true⟩, ⟨(5113 / 6300), (977 / 1200), 4, 8, 0, true⟩, ⟨(79 / 108), (31231 / 42525), 4, 9, 1, true⟩, ⟨(31231 / 42525), (56071 / 75600), 5, 8, 1, true⟩, ⟨(56071 / 75600), (184 / 245), 6, 7, 1, true⟩, ⟨(184 / 245), (43289 / 56700), 7, 6, 1, true⟩, ⟨(43289 / 56700), (18449 / 23625), 8, 5, 1, true⟩, ⟨(18449 / 23625), (12463 / 15750), 9, 4, 1, true⟩, ⟨(12463 / 15750), (18811 / 23625), 2, 10, 1, true⟩, ⟨(18811 / 23625), (2521 / 3150), 9, 4, 1, true⟩, ⟨(2521 / 3150), (22951 / 28350), 3, 9, 1, true⟩, ⟨(22951 / 28350), (5113 / 6300), 10, 3, 1, true⟩, ⟨(5113 / 6300), (977 / 1200), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(1411 / 432), (31231 / 9450), 4, 2, 0, true⟩, ⟨(1411 / 432), (31231 / 9450), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(2749 / 864), (10169 / 3150), 9, 1, 0, true⟩, ⟨(5113 / 1575), (3527 / 1080), 4, 2, 0, true⟩, ⟨(2749 / 864), (10169 / 3150), 9, 1, 1, true⟩, ⟨(5113 / 1575), (3527 / 1080), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(1265 / 432), (56071 / 18900), 5, 2, 0, true⟩, ⟨(56071 / 18900), (32531 / 10800), 9, 1, 0, true⟩, ⟨(1265 / 432), (56071 / 18900), 5, 2, 1, true⟩, ⟨(56071 / 18900), (32531 / 10800), 9, 1, 1, true⟩], .reduced 16 1 3 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(373 / 144), (92 / 35), 6, 2, 0, true⟩, ⟨(12463 / 4725), (37622 / 14175), 2, 3, 0, true⟩, ⟨(373 / 144), (92 / 35), 6, 2, 1, true⟩, ⟨(12463 / 4725), (37622 / 14175), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(2165 / 864), (2663 / 1050), 10, 1, 0, true⟩, ⟨(2663 / 1050), (4661 / 1800), 6, 2, 0, true⟩, ⟨(2165 / 864), (2663 / 1050), 10, 1, 1, true⟩, ⟨(2663 / 1050), (4661 / 1800), 6, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(1873 / 864), (31231 / 14175), 4, 3, 0, true⟩, ⟨(31231 / 14175), (12157 / 5400), 7, 2, 0, true⟩, ⟨(1873 / 864), (31231 / 14175), 4, 3, 1, true⟩, ⟨(31231 / 14175), (12157 / 5400), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(3187 / 864), (1543 / 400), 8, 1, 0, true⟩, ⟨(3187 / 864), (1543 / 400), 8, 1, 1, true⟩], .basic (.sublevel [21, 31] 3), .basic (.window [0, 5, 23]), .basic (.window [1, 14, 31, 31])]
  weight := ![(1 / 8), (1 / 8), (1 / 8), (7 / 8), (7 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (1 / 4), (1 / 4), 2, 1, (3 / 8), (3 / 8), (3 / 8), 1, (5 / 8), (5 / 8), (5 / 8), 1, 1, (1 / 4), (3 / 4), (3 / 8)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (73 / 108)
  high := (913 / 1350)

theorem sixPhase025_verified : sixPhase025.Verified ((5754269 / 5896800) : ℚ) := by
  decide +kernel

theorem sixPhase025_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((73 / 108) : ℚ) : ℝ)≤A) (hr : A≤(((913 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase025_verified hl hr p src prof mono hzero).trans
    (show (((5754269 / 5896800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase025, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase026 : SixPhaseCertificate 27 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(197 / 270), (10903 / 14850), 4, 9, 0, true⟩, ⟨(10903 / 14850), (19573 / 26400), 5, 8, 0, true⟩, ⟨(19573 / 26400), (289 / 385), 6, 7, 0, true⟩, ⟨(289 / 385), (15107 / 19800), 7, 6, 0, true⟩, ⟨(15107 / 19800), (6437 / 8250), 8, 5, 0, true⟩, ⟨(6437 / 8250), (1187 / 1500), 9, 4, 0, true⟩, ⟨(1187 / 1500), (3284 / 4125), 2, 10, 0, true⟩, ⟨(3284 / 4125), (2161 / 2700), 9, 4, 0, true⟩, ⟨(2161 / 2700), (2671 / 3300), 3, 9, 0, true⟩, ⟨(2671 / 3300), (487 / 600), 10, 3, 0, true⟩, ⟨(487 / 600), (5849 / 7200), 4, 8, 0, true⟩, ⟨(197 / 270), (10903 / 14850), 4, 9, 1, true⟩, ⟨(10903 / 14850), (19573 / 26400), 5, 8, 1, true⟩, ⟨(19573 / 26400), (289 / 385), 6, 7, 1, true⟩, ⟨(289 / 385), (15107 / 19800), 7, 6, 1, true⟩, ⟨(15107 / 19800), (6437 / 8250), 8, 5, 1, true⟩, ⟨(6437 / 8250), (1187 / 1500), 9, 4, 1, true⟩, ⟨(1187 / 1500), (3284 / 4125), 2, 10, 1, true⟩, ⟨(3284 / 4125), (2161 / 2700), 9, 4, 1, true⟩, ⟨(2161 / 2700), (2671 / 3300), 3, 9, 1, true⟩, ⟨(2671 / 3300), (487 / 600), 10, 3, 1, true⟩, ⟨(487 / 600), (5849 / 7200), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(3527 / 1080), (10903 / 3300), 4, 2, 0, true⟩, ⟨(3527 / 1080), (10903 / 3300), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(34357 / 10800), (3547 / 1100), 9, 1, 0, true⟩, ⟨(487 / 150), (2351 / 720), 4, 2, 0, true⟩, ⟨(34357 / 10800), (3547 / 1100), 9, 1, 1, true⟩, ⟨(487 / 150), (2351 / 720), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(15809 / 5400), (19573 / 6600), 5, 2, 0, true⟩, ⟨(19573 / 6600), (21683 / 7200), 9, 1, 0, true⟩, ⟨(15809 / 5400), (19573 / 6600), 5, 2, 1, true⟩, ⟨(19573 / 6600), (21683 / 7200), 9, 1, 1, true⟩], .reduced 16 1 3 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(4661 / 1800), (289 / 110), 6, 2, 0, true⟩, ⟨(1187 / 450), (6568 / 2475), 2, 3, 0, true⟩, ⟨(4661 / 1800), (289 / 110), 6, 2, 1, true⟩, ⟨(1187 / 450), (6568 / 2475), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(27053 / 10800), (761 / 300), 10, 1, 0, true⟩, ⟨(761 / 300), (9319 / 3600), 6, 2, 0, true⟩, ⟨(27053 / 10800), (761 / 300), 10, 1, 1, true⟩, ⟨(761 / 300), (9319 / 3600), 6, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(23401 / 10800), (10903 / 4950), 4, 3, 0, true⟩, ⟨(10903 / 4950), (8101 / 3600), 7, 2, 0, true⟩, ⟨(23401 / 10800), (10903 / 4950), 4, 3, 1, true⟩, ⟨(10903 / 4950), (8101 / 3600), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(7967 / 2160), (27773 / 7200), 8, 1, 0, true⟩, ⟨(7967 / 2160), (27773 / 7200), 8, 1, 1, true⟩], .basic (.sublevel [21, 31] 3), .basic (.window [0, 5, 23]), .basic (.window [1, 14, 31, 31])]
  weight := ![(1 / 8), (1 / 8), (1 / 8), (7 / 8), (7 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (1 / 4), (1 / 4), 2, 1, (3 / 8), (3 / 8), (3 / 8), 1, (5 / 8), (5 / 8), (5 / 8), 1, 1, (1 / 4), (3 / 4), (3 / 8)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (913 / 1350)
  high := (203 / 300)

theorem sixPhase026_verified : sixPhase026.Verified ((3020449 / 3088800) : ℚ) := by
  decide +kernel

theorem sixPhase026_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((913 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((203 / 300) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase026_verified hl hr p src prof mono hzero).trans
    (show (((3020449 / 3088800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase026, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase027 : SixPhaseCertificate 27 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 22 ![⟨(131 / 180), (126179 / 173250), 3, 10, 0, true⟩, ⟨(126179 / 173250), (343348 / 467775), 4, 9, 0, true⟩, ⟨(343348 / 467775), (308159 / 415800), 5, 8, 0, true⟩, ⟨(308159 / 415800), (2022 / 2695), 6, 7, 0, true⟩, ⟨(2022 / 2695), (237781 / 311850), 7, 6, 0, true⟩, ⟨(237781 / 311850), (202592 / 259875), 8, 5, 0, true⟩, ⟨(202592 / 259875), (6232 / 7875), 9, 4, 0, true⟩, ⟨(6232 / 7875), (206863 / 259875), 2, 10, 0, true⟩, ⟨(206863 / 259875), (3782 / 4725), 9, 4, 0, true⟩, ⟨(3782 / 4725), (126179 / 155925), 3, 9, 0, true⟩, ⟨(126179 / 155925), (1459 / 1800), 10, 3, 0, true⟩, ⟨(131 / 180), (126179 / 173250), 3, 10, 1, true⟩, ⟨(126179 / 173250), (343348 / 467775), 4, 9, 1, true⟩, ⟨(343348 / 467775), (308159 / 415800), 5, 8, 1, true⟩, ⟨(308159 / 415800), (2022 / 2695), 6, 7, 1, true⟩, ⟨(2022 / 2695), (237781 / 311850), 7, 6, 1, true⟩, ⟨(237781 / 311850), (202592 / 259875), 8, 5, 1, true⟩, ⟨(202592 / 259875), (6232 / 7875), 9, 4, 1, true⟩, ⟨(6232 / 7875), (206863 / 259875), 2, 10, 1, true⟩, ⟨(206863 / 259875), (3782 / 4725), 9, 4, 1, true⟩, ⟨(3782 / 4725), (126179 / 155925), 3, 9, 1, true⟩, ⟨(126179 / 155925), (1459 / 1800), 10, 3, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(2351 / 720), (171674 / 51975), 4, 2, 0, true⟩, ⟨(2351 / 720), (171674 / 51975), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(22901 / 7200), (55801 / 17325), 9, 1, 0, true⟩, ⟨(5114 / 1575), (1763 / 540), 4, 2, 0, true⟩, ⟨(22901 / 7200), (55801 / 17325), 9, 1, 1, true⟩, ⟨(5114 / 1575), (1763 / 540), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(10537 / 3600), (308159 / 103950), 5, 2, 0, true⟩, ⟨(308159 / 103950), (16259 / 5400), 9, 1, 0, true⟩, ⟨(10537 / 3600), (308159 / 103950), 5, 2, 1, true⟩, ⟨(308159 / 103950), (16259 / 5400), 9, 1, 1, true⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9319 / 3600), (1011 / 385), 6, 2, 0, true⟩, ⟨(12464 / 4725), (413726 / 155925), 2, 3, 0, true⟩, ⟨(9319 / 3600), (1011 / 385), 6, 2, 1, true⟩, ⟨(12464 / 4725), (413726 / 155925), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(18029 / 7200), (444 / 175), 10, 1, 0, true⟩, ⟨(444 / 175), (2329 / 900), 6, 2, 0, true⟩, ⟨(18029 / 7200), (444 / 175), 10, 1, 1, true⟩, ⟨(444 / 175), (2329 / 900), 6, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(15593 / 7200), (343348 / 155925), 4, 3, 0, true⟩, ⟨(343348 / 155925), (6073 / 2700), 7, 2, 0, true⟩, ⟨(15593 / 7200), (343348 / 155925), 4, 3, 1, true⟩, ⟨(343348 / 155925), (6073 / 2700), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(5311 / 1440), (6943 / 1800), 8, 1, 0, true⟩, ⟨(5311 / 1440), (6943 / 1800), 8, 1, 1, true⟩], .basic (.sublevel [21, 31] 3), .basic (.window [0, 5, 23]), .basic (.window [1, 14, 31, 31])]
  weight := ![(3 / 4), (1 / 8), (1 / 8), (7 / 8), (7 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (5 / 8), (1 / 4), (1 / 4), 2, 1, 1, (3 / 8), (3 / 8), 1, (5 / 8), (5 / 8), 1, 1, (1 / 4), (3 / 4), (3 / 8)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (203 / 300)
  high := (457 / 675)

theorem sixPhase027_verified : sixPhase027.Verified ((63561899 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase027_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((203 / 300) : ℚ) : ℝ)≤A) (hr : A≤(((457 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase027_verified hl hr p src prof mono hzero).trans
    (show (((63561899 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase027, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase028 : SixPhaseCertificate 26 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(98 / 135), (504613 / 693000), 3, 10, 0, true⟩, ⟨(504613 / 693000), (686503 / 935550), 4, 9, 0, true⟩, ⟨(686503 / 935550), (1232173 / 1663200), 5, 8, 0, true⟩, ⟨(1232173 / 1663200), (2021 / 2695), 6, 7, 0, true⟩, ⟨(2021 / 2695), (950507 / 1247400), 7, 6, 0, true⟩, ⟨(950507 / 1247400), (404837 / 519750), 8, 5, 0, true⟩, ⟨(404837 / 519750), (24929 / 31500), 9, 4, 0, true⟩, ⟨(24929 / 31500), (206834 / 259875), 2, 10, 0, true⟩, ⟨(206834 / 259875), (1681 / 2100), 9, 4, 0, true⟩, ⟨(1681 / 2100), (647 / 800), 3, 9, 0, true⟩, ⟨(98 / 135), (504613 / 693000), 3, 10, 1, true⟩, ⟨(504613 / 693000), (686503 / 935550), 4, 9, 1, true⟩, ⟨(686503 / 935550), (1232173 / 1663200), 5, 8, 1, true⟩, ⟨(1232173 / 1663200), (2021 / 2695), 6, 7, 1, true⟩, ⟨(2021 / 2695), (950507 / 1247400), 7, 6, 1, true⟩, ⟨(950507 / 1247400), (404837 / 519750), 8, 5, 1, true⟩, ⟨(404837 / 519750), (24929 / 31500), 9, 4, 1, true⟩, ⟨(24929 / 31500), (206834 / 259875), 2, 10, 1, true⟩, ⟨(206834 / 259875), (1681 / 2100), 9, 4, 1, true⟩, ⟨(1681 / 2100), (647 / 800), 3, 9, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(1763 / 540), (686503 / 207900), 4, 2, 0, true⟩, ⟨(1763 / 540), (686503 / 207900), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(17173 / 5400), (222947 / 69300), 9, 1, 0, true⟩, ⟨(10229 / 3150), (7051 / 2160), 4, 2, 0, true⟩, ⟨(17173 / 5400), (222947 / 69300), 9, 1, 1, true⟩, ⟨(10229 / 3150), (7051 / 2160), 4, 2, 1, true⟩], .reduced 13 1 4 (by decide) 4 ![⟨(7901 / 2700), (1232173 / 415800), 5, 2, 0, true⟩, ⟨(1232173 / 415800), (65023 / 21600), 9, 1, 0, true⟩, ⟨(7901 / 2700), (1232173 / 415800), 5, 2, 1, true⟩, ⟨(1232173 / 415800), (65023 / 21600), 9, 1, 1, true⟩], .reduced 16 1 3 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(2329 / 900), (2021 / 770), 6, 2, 0, true⟩, ⟨(24929 / 9450), (413668 / 155925), 2, 3, 0, true⟩, ⟨(2329 / 900), (2021 / 770), 6, 2, 1, true⟩, ⟨(24929 / 9450), (413668 / 155925), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(13517 / 5400), (5329 / 2100), 10, 1, 0, true⟩, ⟨(5329 / 2100), (9313 / 3600), 6, 2, 0, true⟩, ⟨(13517 / 5400), (5329 / 2100), 10, 1, 1, true⟩, ⟨(5329 / 2100), (9313 / 3600), 6, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(10229 / 4725), (686503 / 311850), 4, 3, 0, true⟩, ⟨(686503 / 311850), (24281 / 10800), 7, 2, 0, true⟩, ⟨(10229 / 4725), (686503 / 311850), 4, 3, 1, true⟩, ⟨(686503 / 311850), (24281 / 10800), 7, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(3983 / 1080), (9257 / 2400), 8, 1, 0, true⟩, ⟨(3983 / 1080), (9257 / 2400), 8, 1, 1, true⟩], .basic (.window [0, 5, 23]), .basic (.window [1, 14, 31, 31]), .basic (.window [19, 31, 31, 31, 31, 31])]
  weight := ![1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (1 / 7), (1 / 7), (1 / 7), (1 / 7), 2, 1, (1 / 7), (1 / 7), (1 / 7), 1, (6 / 7), (6 / 7), (6 / 7), 1, 1, (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (457 / 675)
  high := (1829 / 2700)

theorem sixPhase028_verified : sixPhase028.Verified ((16547309 / 16816800) : ℚ) := by
  decide +kernel

theorem sixPhase028_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((457 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((1829 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase028_verified hl hr p src prof mono hzero).trans
    (show (((16547309 / 16816800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase028, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase029 : SixPhaseCertificate 24 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(391 / 540), (16817 / 23100), 3, 10, 0, true⟩, ⟨(16817 / 23100), (22877 / 31185), 4, 9, 0, true⟩, ⟨(22877 / 31185), (41057 / 55440), 5, 8, 0, true⟩, ⟨(41057 / 55440), (404 / 539), 6, 7, 0, true⟩, ⟨(404 / 539), (31663 / 41580), 7, 6, 0, true⟩, ⟨(31663 / 41580), (13483 / 17325), 8, 5, 0, true⟩, ⟨(13483 / 17325), (277 / 350), 9, 4, 0, true⟩, ⟨(277 / 350), (13787 / 17325), 2, 10, 0, true⟩, ⟨(13787 / 17325), (1513 / 1890), 9, 4, 0, true⟩, ⟨(1513 / 1890), (581 / 720), 3, 9, 0, true⟩, ⟨(391 / 540), (16817 / 23100), 3, 10, 1, true⟩, ⟨(16817 / 23100), (22877 / 31185), 4, 9, 1, true⟩, ⟨(22877 / 31185), (41057 / 55440), 5, 8, 1, true⟩, ⟨(41057 / 55440), (404 / 539), 6, 7, 1, true⟩, ⟨(404 / 539), (31663 / 41580), 7, 6, 1, true⟩, ⟨(31663 / 41580), (13483 / 17325), 8, 5, 1, true⟩, ⟨(13483 / 17325), (277 / 350), 9, 4, 1, true⟩, ⟨(277 / 350), (13787 / 17325), 2, 10, 1, true⟩, ⟨(13787 / 17325), (1513 / 1890), 9, 4, 1, true⟩, ⟨(1513 / 1890), (581 / 720), 3, 9, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(31597 / 10800), (41057 / 13860), 5, 2, 0, true⟩, ⟨(41057 / 13860), (2167 / 720), 9, 1, 0, true⟩, ⟨(31597 / 10800), (41057 / 13860), 5, 2, 1, true⟩, ⟨(41057 / 13860), (2167 / 720), 9, 1, 1, true⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9313 / 3600), (202 / 77), 6, 2, 0, true⟩, ⟨(277 / 105), (27574 / 10395), 2, 3, 0, true⟩, ⟨(9313 / 3600), (202 / 77), 6, 2, 1, true⟩, ⟨(277 / 105), (27574 / 10395), 2, 3, 1, true⟩], .reduced 18 1 3 (by decide) 4 ![⟨(54049 / 21600), (8786 / 3465), 10, 1, 0, true⟩, ⟨(533 / 210), (931 / 360), 6, 2, 0, true⟩, ⟨(54049 / 21600), (8786 / 3465), 10, 1, 1, true⟩, ⟨(533 / 210), (931 / 360), 6, 2, 1, true⟩], .reduced 30 1 2 (by decide) 4 ![⟨(32101 / 21600), (31663 / 20790), 7, 3, 0, true⟩, ⟨(31663 / 20790), (113 / 72), 9, 2, 0, true⟩, ⟨(32101 / 21600), (31663 / 20790), 7, 3, 1, true⟩, ⟨(31663 / 20790), (113 / 72), 9, 2, 1, true⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15931 / 4320), (2777 / 720), 8, 1, 0, true⟩, ⟨(15931 / 4320), (2777 / 720), 8, 1, 1, true⟩], .basic (.window [1, 5, 22]), .basic (.window [5, 9, 31, 31]), .basic (.window [1, 31, 31, 31, 31]), .basic (.window [19, 31, 31, 31, 31, 31])]
  weight := ![1, 1, (19 / 20), (19 / 20), (19 / 20), (19 / 20), 1, 1, 1, (1 / 10), (1 / 10), (1 / 10), 2, 1, 1, 1, 1, 1, 1, 1, (9 / 10), (1 / 20), (1 / 10), (1 / 10)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1829 / 2700)
  high := (61 / 90)

theorem sixPhase029_verified : sixPhase029.Verified ((1937633 / 1965600) : ℚ) := by
  decide +kernel

theorem sixPhase029_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1829 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((61 / 90) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase029_verified hl hr p src prof mono hzero).trans
    (show (((1937633 / 1965600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase029, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
