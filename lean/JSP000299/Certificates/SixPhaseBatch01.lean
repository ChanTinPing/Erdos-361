import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase005 : SixPhaseCertificate 23 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .reduced 39 1 1 (by decide) 14 ![⟨(83 / 108), (22969 / 29700), 7, 6, 0, true⟩, ⟨(22969 / 29700), (593 / 750), 8, 5, 0, true⟩, ⟨(593 / 750), (9881 / 12375), 2, 10, 0, true⟩, ⟨(9881 / 12375), (1079 / 1350), 9, 4, 0, true⟩, ⟨(1079 / 1350), (12071 / 14850), 3, 9, 0, true⟩, ⟨(12071 / 14850), (16451 / 19800), 4, 8, 0, true⟩, ⟨(16451 / 19800), (3061 / 3600), 5, 7, 0, true⟩, ⟨(83 / 108), (22969 / 29700), 7, 6, 1, true⟩, ⟨(22969 / 29700), (593 / 750), 8, 5, 1, true⟩, ⟨(593 / 750), (9881 / 12375), 2, 10, 1, true⟩, ⟨(9881 / 12375), (1079 / 1350), 9, 4, 1, true⟩, ⟨(1079 / 1350), (12071 / 14850), 3, 9, 1, true⟩, ⟨(12071 / 14850), (16451 / 19800), 4, 8, 1, true⟩, ⟨(16451 / 19800), (3061 / 3600), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .basic (.phase 7 1 5 (by decide)), .reduced 8 1 5 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(1877 / 720), (593 / 225), 6, 2, 0, true⟩, ⟨(593 / 225), (19762 / 7425), 2, 3, 0, true⟩, ⟨(1877 / 720), (593 / 225), 6, 2, 1, true⟩, ⟨(593 / 225), (19762 / 7425), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(9457 / 4320), (16451 / 7425), 4, 3, 0, true⟩, ⟨(16451 / 7425), (1363 / 600), 7, 2, 0, true⟩, ⟨(9457 / 4320), (16451 / 7425), 4, 3, 1, true⟩, ⟨(16451 / 7425), (1363 / 600), 7, 2, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(2599 / 720), (12071 / 3300), 3, 2, 0, true⟩, ⟨(12071 / 3300), (593 / 150), 8, 1, 0, true⟩, ⟨(593 / 150), (9881 / 2475), 2, 2, 0, true⟩, ⟨(2599 / 720), (12071 / 3300), 3, 2, 1, true⟩, ⟨(12071 / 3300), (593 / 150), 8, 1, 1, true⟩, ⟨(593 / 150), (9881 / 2475), 2, 2, 1, true⟩], .reduced 1 6 5 (by decide) 6 ![⟨(1079 / 300), (12071 / 3300), 3, 2, 0, true⟩, ⟨(12071 / 3300), (593 / 150), 8, 1, 0, true⟩, ⟨(593 / 150), (9881 / 2475), 2, 2, 0, true⟩, ⟨(1079 / 300), (12071 / 3300), 3, 2, 1, true⟩, ⟨(12071 / 3300), (593 / 150), 8, 1, 1, true⟩, ⟨(593 / 150), (9881 / 2475), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(2599 / 720), (12071 / 3300), 3, 2, 0, true⟩, ⟨(12071 / 3300), (7099 / 1800), 8, 1, 0, true⟩, ⟨(2599 / 720), (12071 / 3300), 3, 2, 1, true⟩, ⟨(12071 / 3300), (7099 / 1800), 8, 1, 1, true⟩], .basic (.sublevel [31, 31] 12), .basic (.window [5, 9, 14]), .basic (.window [9, 23, 23, 23])]
  weight := ![(5 / 12), (5 / 12), (5 / 12), 1, (1 / 2), (11 / 12), (11 / 12), (5 / 12), (5 / 12), 1, (17 / 12), 1, (5 / 12), (5 / 12), (5 / 12), 1, 1, (7 / 12), (5 / 12), (5 / 12), (1 / 2), (7 / 12), (1 / 3)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (361 / 540)
  high := (301 / 450)

theorem sixPhase005_verified : sixPhase005.Verified ((3668617 / 3991680) : ℚ) := by
  decide +kernel

theorem sixPhase005_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((361 / 540) : ℚ) : ℝ)≤A) (hr : A≤(((301 / 450) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase005_verified hl hr p src prof mono hzero).trans
    (show (((3668617 / 3991680) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase005, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase006 : SixPhaseCertificate 20 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 14 ![⟨(23 / 30), (964081 / 1247400), 7, 6, 0, true⟩, ⟨(964081 / 1247400), (24907 / 31500), 8, 5, 0, true⟩, ⟨(24907 / 31500), (207472 / 259875), 2, 10, 0, true⟩, ⟨(207472 / 259875), (15107 / 18900), 9, 4, 0, true⟩, ⟨(15107 / 18900), (506879 / 623700), 3, 9, 0, true⟩, ⟨(506879 / 623700), (690749 / 831600), 4, 8, 0, true⟩, ⟨(690749 / 831600), (6109 / 7200), 5, 7, 0, true⟩, ⟨(23 / 30), (964081 / 1247400), 7, 6, 1, true⟩, ⟨(964081 / 1247400), (24907 / 31500), 8, 5, 1, true⟩, ⟨(24907 / 31500), (207472 / 259875), 2, 10, 1, true⟩, ⟨(207472 / 259875), (15107 / 18900), 9, 4, 1, true⟩, ⟨(15107 / 18900), (506879 / 623700), 3, 9, 1, true⟩, ⟨(506879 / 623700), (690749 / 831600), 4, 8, 1, true⟩, ⟨(690749 / 831600), (6109 / 7200), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 17 1 3 (by decide) 4 ![⟨(4691 / 1800), (24907 / 9450), 6, 2, 0, true⟩, ⟨(24907 / 9450), (414944 / 155925), 2, 3, 0, true⟩, ⟨(4691 / 1800), (24907 / 9450), 6, 2, 1, true⟩, ⟨(24907 / 9450), (414944 / 155925), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(7877 / 3600), (690749 / 311850), 4, 3, 0, true⟩, ⟨(690749 / 311850), (24523 / 10800), 7, 2, 0, true⟩, ⟨(7877 / 3600), (690749 / 311850), 4, 3, 1, true⟩, ⟨(690749 / 311850), (24523 / 10800), 7, 2, 1, true⟩], .reduced 1 5 5 (by decide) 6 ![⟨(6497 / 1800), (506879 / 138600), 3, 2, 0, true⟩, ⟨(506879 / 138600), (24907 / 6300), 8, 1, 0, true⟩, ⟨(24907 / 6300), (207472 / 51975), 2, 2, 0, true⟩, ⟨(6497 / 1800), (506879 / 138600), 3, 2, 1, true⟩, ⟨(506879 / 138600), (24907 / 6300), 8, 1, 1, true⟩, ⟨(24907 / 6300), (207472 / 51975), 2, 2, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(15107 / 4200), (506879 / 138600), 3, 2, 0, true⟩, ⟨(506879 / 138600), (42593 / 10800), 8, 1, 0, true⟩, ⟨(15107 / 4200), (506879 / 138600), 3, 2, 1, true⟩, ⟨(506879 / 138600), (42593 / 10800), 8, 1, 1, true⟩], .basic (.sublevel [31, 31] 12), .basic (.window [5, 9, 14]), .basic (.window [9, 23, 23, 23])]
  weight := ![(5 / 12), (5 / 12), (5 / 12), 1, (1 / 2), (11 / 12), (11 / 12), (5 / 12), (5 / 12), 1, 1, (17 / 12), 1, (5 / 12), 1, 1, (5 / 12), (1 / 2), (7 / 12), (1 / 3)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (301 / 450)
  high := (1807 / 2700)

theorem sixPhase006_verified : sixPhase006.Verified ((178184029 / 194594400) : ℚ) := by
  decide +kernel

theorem sixPhase006_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((301 / 450) : ℚ) : ℝ)≤A) (hr : A≤(((1807 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase006_verified hl hr p src prof mono hzero).trans
    (show (((178184029 / 194594400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase006, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase007 : SixPhaseCertificate 20 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 14 ![⟨(413 / 540), (120433 / 155925), 7, 6, 0, true⟩, ⟨(120433 / 155925), (6227 / 7875), 8, 5, 0, true⟩, ⟨(6227 / 7875), (207443 / 259875), 2, 10, 0, true⟩, ⟨(207443 / 259875), (1259 / 1575), 9, 4, 0, true⟩, ⟨(1259 / 1575), (126694 / 155925), 3, 9, 0, true⟩, ⟨(126694 / 155925), (172639 / 207900), 4, 8, 0, true⟩, ⟨(172639 / 207900), (127 / 150), 5, 7, 0, true⟩, ⟨(413 / 540), (120433 / 155925), 7, 6, 1, true⟩, ⟨(120433 / 155925), (6227 / 7875), 8, 5, 1, true⟩, ⟨(6227 / 7875), (207443 / 259875), 2, 10, 1, true⟩, ⟨(207443 / 259875), (1259 / 1575), 9, 4, 1, true⟩, ⟨(1259 / 1575), (126694 / 155925), 3, 9, 1, true⟩, ⟨(126694 / 155925), (172639 / 207900), 4, 8, 1, true⟩, ⟨(172639 / 207900), (127 / 150), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 17 1 3 (by decide) 4 ![⟨(9379 / 3600), (12454 / 4725), 6, 2, 0, true⟩, ⟨(12454 / 4725), (414886 / 155925), 2, 3, 0, true⟩, ⟨(9379 / 3600), (12454 / 4725), 6, 2, 1, true⟩, ⟨(12454 / 4725), (414886 / 155925), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(47239 / 21600), (345278 / 155925), 4, 3, 0, true⟩, ⟨(345278 / 155925), (1532 / 675), 7, 2, 0, true⟩, ⟨(47239 / 21600), (345278 / 155925), 4, 3, 1, true⟩, ⟨(345278 / 155925), (1532 / 675), 7, 2, 1, true⟩], .reduced 1 5 5 (by decide) 6 ![⟨(4331 / 1200), (63347 / 17325), 3, 2, 0, true⟩, ⟨(63347 / 17325), (6227 / 1575), 8, 1, 0, true⟩, ⟨(6227 / 1575), (207443 / 51975), 2, 2, 0, true⟩, ⟨(4331 / 1200), (63347 / 17325), 3, 2, 1, true⟩, ⟨(63347 / 17325), (6227 / 1575), 8, 1, 1, true⟩, ⟨(6227 / 1575), (207443 / 51975), 2, 2, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(1259 / 350), (63347 / 17325), 3, 2, 0, true⟩, ⟨(63347 / 17325), (2662 / 675), 8, 1, 0, true⟩, ⟨(1259 / 350), (63347 / 17325), 3, 2, 1, true⟩, ⟨(63347 / 17325), (2662 / 675), 8, 1, 1, true⟩], .basic (.sublevel [31, 31] 12), .basic (.window [5, 9, 14]), .basic (.window [9, 23, 23, 23])]
  weight := ![(5 / 12), (5 / 12), (5 / 12), 1, (1 / 2), (11 / 12), (11 / 12), (5 / 12), (5 / 12), 1, 1, (17 / 12), 1, (5 / 12), 1, 1, (5 / 12), (1 / 2), (7 / 12), (1 / 3)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1807 / 2700)
  high := (452 / 675)

theorem sixPhase007_verified : sixPhase007.Verified ((710722637 / 778377600) : ℚ) := by
  decide +kernel

theorem sixPhase007_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1807 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((452 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase007_verified hl hr p src prof mono hzero).trans
    (show (((710722637 / 778377600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase007, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase008 : SixPhaseCertificate 38 42 8 1 where
  rows := ![.basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 7 8), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .reduced 33 1 1 (by decide) 6 ![⟨(854 / 675), (3403 / 2625), 6, 4, 0, true⟩, ⟨(3403 / 2625), (8303 / 6300), 4, 5, 0, true⟩, ⟨(8303 / 6300), (7682 / 5775), 2, 6, 0, true⟩, ⟨(854 / 675), (3403 / 2625), 6, 4, 1, true⟩, ⟨(3403 / 2625), (8303 / 6300), 4, 5, 1, true⟩, ⟨(8303 / 6300), (7682 / 5775), 2, 6, 1, true⟩], .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 14 ![⟨(103 / 135), (11887 / 15400), 7, 6, 0, true⟩, ⟨(11887 / 15400), (8303 / 10500), 8, 5, 0, true⟩, ⟨(8303 / 10500), (7682 / 9625), 2, 10, 0, true⟩, ⟨(7682 / 9625), (15109 / 18900), 9, 4, 0, true⟩, ⟨(15109 / 18900), (56297 / 69300), 3, 9, 0, true⟩, ⟨(56297 / 69300), (25569 / 30800), 4, 8, 0, true⟩, ⟨(25569 / 30800), (6083 / 7200), 5, 7, 0, true⟩, ⟨(103 / 135), (11887 / 15400), 7, 6, 1, true⟩, ⟨(11887 / 15400), (8303 / 10500), 8, 5, 1, true⟩, ⟨(8303 / 10500), (7682 / 9625), 2, 10, 1, true⟩, ⟨(7682 / 9625), (15109 / 18900), 9, 4, 1, true⟩, ⟨(15109 / 18900), (56297 / 69300), 3, 9, 1, true⟩, ⟨(56297 / 69300), (25569 / 30800), 4, 8, 1, true⟩, ⟨(25569 / 30800), (6083 / 7200), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .basic (.phase 7 1 5 (by decide)), .reduced 14 1 4 (by decide) 2 ![⟨(2423 / 840), (10579 / 3600), 5, 2, 0, true⟩, ⟨(2423 / 840), (10579 / 3600), 5, 2, 1, true⟩], .reduced 16 1 4 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(586 / 225), (8303 / 3150), 6, 2, 0, true⟩, ⟨(8303 / 3150), (15364 / 5775), 2, 3, 0, true⟩, ⟨(586 / 225), (8303 / 3150), 6, 2, 1, true⟩, ⟨(8303 / 3150), (15364 / 5775), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(2951 / 1350), (8523 / 3850), 4, 3, 0, true⟩, ⟨(8523 / 3850), (8167 / 3600), 7, 2, 0, true⟩, ⟨(2951 / 1350), (8523 / 3850), 4, 3, 1, true⟩, ⟨(8523 / 3850), (8167 / 3600), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(3403 / 1575), (15731 / 7200), 4, 3, 0, true⟩, ⟨(3403 / 1575), (15731 / 7200), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(1306 / 675), (8303 / 4200), 5, 3, 0, true⟩, ⟨(8303 / 4200), (3841 / 1925), 2, 4, 0, true⟩, ⟨(1306 / 675), (8303 / 4200), 5, 3, 1, true⟩, ⟨(8303 / 4200), (3841 / 1925), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(15109 / 10500), (56297 / 38500), 3, 5, 0, true⟩, ⟨(56297 / 38500), (45979 / 30800), 5, 4, 0, true⟩, ⟨(45979 / 30800), (10907 / 7200), 7, 3, 0, true⟩, ⟨(15109 / 10500), (56297 / 38500), 3, 5, 1, true⟩, ⟨(56297 / 38500), (45979 / 30800), 5, 4, 1, true⟩, ⟨(45979 / 30800), (10907 / 7200), 7, 3, 1, true⟩], .reduced 32 1 2 (by decide) 0 ![], .reduced 1 5 5 (by decide) 6 ![⟨(812 / 225), (56297 / 15400), 3, 2, 0, true⟩, ⟨(56297 / 15400), (8303 / 2100), 8, 1, 0, true⟩, ⟨(8303 / 2100), (7682 / 1925), 2, 2, 0, true⟩, ⟨(812 / 225), (56297 / 15400), 3, 2, 1, true⟩, ⟨(56297 / 15400), (8303 / 2100), 8, 1, 1, true⟩, ⟨(8303 / 2100), (7682 / 1925), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(812 / 225), (56297 / 15400), 3, 2, 0, true⟩, ⟨(56297 / 15400), (14197 / 3600), 8, 1, 0, true⟩, ⟨(812 / 225), (56297 / 15400), 3, 2, 1, true⟩, ⟨(56297 / 15400), (14197 / 3600), 8, 1, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(15109 / 4200), (56297 / 15400), 3, 2, 0, true⟩, ⟨(56297 / 15400), (14197 / 3600), 8, 1, 0, true⟩, ⟨(15109 / 4200), (56297 / 15400), 3, 2, 1, true⟩, ⟨(56297 / 15400), (14197 / 3600), 8, 1, 1, true⟩]]
  weight := ![1, 4, 4, 4, 4, 1, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 2, 1]
  measured := [0, 8, 16, 24, 32, 40]
  low := (452 / 675)
  high := (67 / 100)

theorem sixPhase008_verified : sixPhase008.Verified ((108077119 / 108108000) : ℚ) := by
  decide +kernel

theorem sixPhase008_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((452 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((67 / 100) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase008_verified hl hr p src prof mono hzero).trans
    (show (((108077119 / 108108000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase008, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase009 : SixPhaseCertificate 38 42 8 1 where
  rows := ![.basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 7 8), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .reduced 33 1 1 (by decide) 8 ![⟨(4549 / 3600), (177 / 140), 8, 3, 0, true⟩, ⟨(177 / 140), (2042 / 1575), 6, 4, 0, true⟩, ⟨(2042 / 1575), (2491 / 1890), 4, 5, 0, true⟩, ⟨(2491 / 1890), (41477 / 31185), 2, 6, 0, true⟩, ⟨(4549 / 3600), (177 / 140), 8, 3, 1, true⟩, ⟨(177 / 140), (2042 / 1575), 6, 4, 1, true⟩, ⟨(2042 / 1575), (2491 / 1890), 4, 5, 1, true⟩, ⟨(2491 / 1890), (41477 / 31185), 2, 6, 1, true⟩], .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 14 ![⟨(137 / 180), (96223 / 124740), 7, 6, 0, true⟩, ⟨(96223 / 124740), (2491 / 3150), 8, 5, 0, true⟩, ⟨(2491 / 3150), (41477 / 51975), 2, 10, 0, true⟩, ⟨(41477 / 51975), (1511 / 1890), 9, 4, 0, true⟩, ⟨(1511 / 1890), (50657 / 62370), 3, 9, 0, true⟩, ⟨(50657 / 62370), (69017 / 83160), 4, 8, 0, true⟩, ⟨(69017 / 83160), (607 / 720), 5, 7, 0, true⟩, ⟨(137 / 180), (96223 / 124740), 7, 6, 1, true⟩, ⟨(96223 / 124740), (2491 / 3150), 8, 5, 1, true⟩, ⟨(2491 / 3150), (41477 / 51975), 2, 10, 1, true⟩, ⟨(41477 / 51975), (1511 / 1890), 9, 4, 1, true⟩, ⟨(1511 / 1890), (50657 / 62370), 3, 9, 1, true⟩, ⟨(50657 / 62370), (69017 / 83160), 4, 8, 1, true⟩, ⟨(69017 / 83160), (607 / 720), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .basic (.phase 7 1 5 (by decide)), .reduced 14 1 4 (by decide) 2 ![⟨(727 / 252), (3173 / 1080), 5, 2, 0, true⟩, ⟨(727 / 252), (3173 / 1080), 5, 2, 1, true⟩], .reduced 16 1 4 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(9373 / 3600), (2491 / 945), 6, 2, 0, true⟩, ⟨(2491 / 945), (82954 / 31185), 2, 3, 0, true⟩, ⟨(9373 / 3600), (2491 / 945), 6, 2, 1, true⟩, ⟨(2491 / 945), (82954 / 31185), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(15731 / 7200), (69017 / 31185), 4, 3, 0, true⟩, ⟨(69017 / 31185), (2449 / 1080), 7, 2, 0, true⟩, ⟨(15731 / 7200), (69017 / 31185), 4, 3, 1, true⟩, ⟨(69017 / 31185), (2449 / 1080), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(2042 / 945), (4717 / 2160), 4, 3, 0, true⟩, ⟨(2042 / 945), (4717 / 2160), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(6961 / 3600), (2491 / 1260), 5, 3, 0, true⟩, ⟨(2491 / 1260), (41477 / 20790), 2, 4, 0, true⟩, ⟨(6961 / 3600), (2491 / 1260), 5, 3, 1, true⟩, ⟨(2491 / 1260), (41477 / 20790), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(1511 / 1050), (50657 / 34650), 3, 5, 0, true⟩, ⟨(50657 / 34650), (124097 / 83160), 5, 4, 0, true⟩, ⟨(124097 / 83160), (3269 / 2160), 7, 3, 0, true⟩, ⟨(1511 / 1050), (50657 / 34650), 3, 5, 1, true⟩, ⟨(50657 / 34650), (124097 / 83160), 5, 4, 1, true⟩, ⟨(124097 / 83160), (3269 / 2160), 7, 3, 1, true⟩], .reduced 32 1 2 (by decide) 0 ![], .reduced 1 5 5 (by decide) 6 ![⟨(12991 / 3600), (50657 / 13860), 3, 2, 0, true⟩, ⟨(50657 / 13860), (2491 / 630), 8, 1, 0, true⟩, ⟨(2491 / 630), (41477 / 10395), 2, 2, 0, true⟩, ⟨(12991 / 3600), (50657 / 13860), 3, 2, 1, true⟩, ⟨(50657 / 13860), (2491 / 630), 8, 1, 1, true⟩, ⟨(2491 / 630), (41477 / 10395), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(12991 / 3600), (50657 / 13860), 3, 2, 0, true⟩, ⟨(50657 / 13860), (4259 / 1080), 8, 1, 0, true⟩, ⟨(12991 / 3600), (50657 / 13860), 3, 2, 1, true⟩, ⟨(50657 / 13860), (4259 / 1080), 8, 1, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(1511 / 420), (50657 / 13860), 3, 2, 0, true⟩, ⟨(50657 / 13860), (4259 / 1080), 8, 1, 0, true⟩, ⟨(1511 / 420), (50657 / 13860), 3, 2, 1, true⟩, ⟨(50657 / 13860), (4259 / 1080), 8, 1, 1, true⟩]]
  weight := ![1, 4, 4, 4, 4, 1, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 2, 1]
  measured := [0, 8, 16, 24, 32, 40]
  low := (67 / 100)
  high := (181 / 270)

theorem sixPhase009_verified : sixPhase009.Verified ((10716383 / 10810800) : ℚ) := by
  decide +kernel

theorem sixPhase009_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((67 / 100) : ℚ) : ℝ)≤A) (hr : A≤(((181 / 270) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase009_verified hl hr p src prof mono hzero).trans
    (show (((10716383 / 10810800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase009, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
