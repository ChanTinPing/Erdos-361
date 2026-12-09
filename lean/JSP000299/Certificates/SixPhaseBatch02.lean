import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase010 : SixPhaseCertificate 37 42 8 1 where
  rows := ![.basic (.mono 1 2), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .reduced 33 1 1 (by decide) 8 ![⟨(1363 / 1080), (5311 / 4200), 8, 3, 0, true⟩, ⟨(5311 / 4200), (10211 / 7875), 6, 4, 0, true⟩, ⟨(10211 / 7875), (24911 / 18900), 4, 5, 0, true⟩, ⟨(24911 / 18900), (207356 / 155925), 2, 6, 0, true⟩, ⟨(1363 / 1080), (5311 / 4200), 8, 3, 1, true⟩, ⟨(5311 / 4200), (10211 / 7875), 6, 4, 1, true⟩, ⟨(10211 / 7875), (24911 / 18900), 4, 5, 1, true⟩, ⟨(24911 / 18900), (207356 / 155925), 2, 6, 1, true⟩], .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 14 ![⟨(41 / 54), (961613 / 1247400), 7, 6, 0, true⟩, ⟨(961613 / 1247400), (24911 / 31500), 8, 5, 0, true⟩, ⟨(24911 / 31500), (207356 / 259875), 2, 10, 0, true⟩, ⟨(207356 / 259875), (1679 / 2100), 9, 4, 0, true⟩, ⟨(1679 / 2100), (506467 / 623700), 3, 9, 0, true⟩, ⟨(506467 / 623700), (689977 / 831600), 4, 8, 0, true⟩, ⟨(689977 / 831600), (673 / 800), 5, 7, 0, true⟩, ⟨(41 / 54), (961613 / 1247400), 7, 6, 1, true⟩, ⟨(961613 / 1247400), (24911 / 31500), 8, 5, 1, true⟩, ⟨(24911 / 31500), (207356 / 259875), 2, 10, 1, true⟩, ⟨(207356 / 259875), (1679 / 2100), 9, 4, 1, true⟩, ⟨(1679 / 2100), (506467 / 623700), 3, 9, 1, true⟩, ⟨(506467 / 623700), (689977 / 831600), 4, 8, 1, true⟩, ⟨(689977 / 831600), (673 / 800), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 14 1 4 (by decide) 2 ![⟨(7271 / 2520), (31723 / 10800), 5, 2, 0, true⟩, ⟨(7271 / 2520), (31723 / 10800), 5, 2, 1, true⟩], .reduced 15 1 4 (by decide) 0 ![], .reduced 16 1 4 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(937 / 360), (24911 / 9450), 6, 2, 0, true⟩, ⟨(24911 / 9450), (414712 / 155925), 2, 3, 0, true⟩, ⟨(937 / 360), (24911 / 9450), 6, 2, 1, true⟩, ⟨(24911 / 9450), (414712 / 155925), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(4717 / 2160), (689977 / 311850), 4, 3, 0, true⟩, ⟨(689977 / 311850), (24479 / 10800), 7, 2, 0, true⟩, ⟨(4717 / 2160), (689977 / 311850), 4, 3, 1, true⟩, ⟨(689977 / 311850), (24479 / 10800), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(10211 / 4725), (47147 / 21600), 4, 3, 0, true⟩, ⟨(10211 / 4725), (47147 / 21600), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(2087 / 1080), (24911 / 12600), 5, 3, 0, true⟩, ⟨(24911 / 12600), (103678 / 51975), 2, 4, 0, true⟩, ⟨(2087 / 1080), (24911 / 12600), 5, 3, 1, true⟩, ⟨(24911 / 12600), (103678 / 51975), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(5037 / 3500), (506467 / 346500), 3, 5, 0, true⟩, ⟨(506467 / 346500), (1240507 / 831600), 5, 4, 0, true⟩, ⟨(1240507 / 831600), (32659 / 21600), 7, 3, 0, true⟩, ⟨(5037 / 3500), (506467 / 346500), 3, 5, 1, true⟩, ⟨(506467 / 346500), (1240507 / 831600), 5, 4, 1, true⟩, ⟨(1240507 / 831600), (32659 / 21600), 7, 3, 1, true⟩], .reduced 32 1 2 (by decide) 0 ![], .reduced 1 5 5 (by decide) 6 ![⟨(433 / 120), (506467 / 138600), 3, 2, 0, true⟩, ⟨(506467 / 138600), (24911 / 6300), 8, 1, 0, true⟩, ⟨(24911 / 6300), (207356 / 51975), 2, 2, 0, true⟩, ⟨(433 / 120), (506467 / 138600), 3, 2, 1, true⟩, ⟨(506467 / 138600), (24911 / 6300), 8, 1, 1, true⟩, ⟨(24911 / 6300), (207356 / 51975), 2, 2, 1, true⟩], .reduced 1 8 5 (by decide) 6 ![⟨(5037 / 1400), (506467 / 138600), 3, 2, 0, true⟩, ⟨(506467 / 138600), (24911 / 6300), 8, 1, 0, true⟩, ⟨(24911 / 6300), (207356 / 51975), 2, 2, 0, true⟩, ⟨(5037 / 1400), (506467 / 138600), 3, 2, 1, true⟩, ⟨(506467 / 138600), (24911 / 6300), 8, 1, 1, true⟩, ⟨(24911 / 6300), (207356 / 51975), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(433 / 120), (506467 / 138600), 3, 2, 0, true⟩, ⟨(506467 / 138600), (42589 / 10800), 8, 1, 0, true⟩, ⟨(433 / 120), (506467 / 138600), 3, 2, 1, true⟩, ⟨(506467 / 138600), (42589 / 10800), 8, 1, 1, true⟩]]
  weight := ![1, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 3]
  measured := [0, 8, 16, 24, 32, 40]
  low := (181 / 270)
  high := (1811 / 2700)

theorem sixPhase010_verified : sixPhase010.Verified ((35416847 / 36036000) : ℚ) := by
  decide +kernel

theorem sixPhase010_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((181 / 270) : ℚ) : ℝ)≤A) (hr : A≤(((1811 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase010_verified hl hr p src prof mono hzero).trans
    (show (((35416847 / 36036000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase010, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase011 : SixPhaseCertificate 38 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 7 8), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .reduced 33 1 1 (by decide) 8 ![⟨(13613 / 10800), (664 / 525), 8, 3, 0, true⟩, ⟨(664 / 525), (3404 / 2625), 6, 4, 0, true⟩, ⟨(3404 / 2625), (692 / 525), 4, 5, 0, true⟩, ⟨(692 / 525), (69109 / 51975), 2, 6, 0, true⟩, ⟨(13613 / 10800), (664 / 525), 8, 3, 1, true⟩, ⟨(664 / 525), (3404 / 2625), 6, 4, 1, true⟩, ⟨(3404 / 2625), (692 / 525), 4, 5, 1, true⟩, ⟨(692 / 525), (69109 / 51975), 2, 6, 1, true⟩], .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 16 ![⟨(409 / 540), (80083 / 103950), 7, 6, 0, true⟩, ⟨(80083 / 103950), (68456 / 86625), 8, 5, 0, true⟩, ⟨(68456 / 86625), (692 / 875), 9, 4, 0, true⟩, ⟨(692 / 875), (69109 / 86625), 2, 10, 0, true⟩, ⟨(69109 / 86625), (3778 / 4725), 9, 4, 0, true⟩, ⟨(3778 / 4725), (42197 / 51975), 3, 9, 0, true⟩, ⟨(42197 / 51975), (28741 / 34650), 4, 8, 0, true⟩, ⟨(28741 / 34650), (1511 / 1800), 5, 7, 0, true⟩, ⟨(409 / 540), (80083 / 103950), 7, 6, 1, true⟩, ⟨(80083 / 103950), (68456 / 86625), 8, 5, 1, true⟩, ⟨(68456 / 86625), (692 / 875), 9, 4, 1, true⟩, ⟨(692 / 875), (69109 / 86625), 2, 10, 1, true⟩, ⟨(69109 / 86625), (3778 / 4725), 9, 4, 1, true⟩, ⟨(3778 / 4725), (42197 / 51975), 3, 9, 1, true⟩, ⟨(42197 / 51975), (28741 / 34650), 4, 8, 1, true⟩, ⟨(28741 / 34650), (1511 / 1800), 5, 7, 1, true⟩], .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .basic (.phase 7 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(7069 / 2160), (57482 / 17325), 4, 2, 0, true⟩, ⟨(7069 / 2160), (57482 / 17325), 4, 2, 1, true⟩], .reduced 14 1 4 (by decide) 2 ![⟨(101 / 35), (881 / 300), 5, 2, 0, true⟩, ⟨(101 / 35), (881 / 300), 5, 2, 1, true⟩], .reduced 16 1 4 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(9367 / 3600), (1384 / 525), 6, 2, 0, true⟩, ⟨(1384 / 525), (138218 / 51975), 2, 3, 0, true⟩, ⟨(9367 / 3600), (1384 / 525), 6, 2, 1, true⟩, ⟨(1384 / 525), (138218 / 51975), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(47147 / 21600), (114964 / 51975), 4, 3, 0, true⟩, ⟨(114964 / 51975), (2039 / 900), 7, 2, 0, true⟩, ⟨(47147 / 21600), (114964 / 51975), 4, 3, 1, true⟩, ⟨(114964 / 51975), (2039 / 900), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(3404 / 1575), (1309 / 600), 4, 3, 0, true⟩, ⟨(3404 / 1575), (1309 / 600), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(20857 / 10800), (346 / 175), 5, 3, 0, true⟩, ⟨(346 / 175), (69109 / 34650), 2, 4, 0, true⟩, ⟨(20857 / 10800), (346 / 175), 5, 3, 1, true⟩, ⟨(346 / 175), (69109 / 34650), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(3778 / 2625), (42197 / 28875), 3, 5, 0, true⟩, ⟨(42197 / 28875), (103337 / 69300), 5, 4, 0, true⟩, ⟨(103337 / 69300), (2719 / 1800), 7, 3, 0, true⟩, ⟨(3778 / 2625), (42197 / 28875), 3, 5, 1, true⟩, ⟨(42197 / 28875), (103337 / 69300), 5, 4, 1, true⟩, ⟨(103337 / 69300), (2719 / 1800), 7, 3, 1, true⟩], .reduced 32 1 2 (by decide) 0 ![], .reduced 1 5 5 (by decide) 6 ![⟨(12989 / 3600), (42197 / 11550), 3, 2, 0, true⟩, ⟨(42197 / 11550), (68456 / 17325), 8, 1, 0, true⟩, ⟨(692 / 175), (69109 / 17325), 2, 2, 0, true⟩, ⟨(12989 / 3600), (42197 / 11550), 3, 2, 1, true⟩, ⟨(42197 / 11550), (68456 / 17325), 8, 1, 1, true⟩, ⟨(692 / 175), (69109 / 17325), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(12989 / 3600), (42197 / 11550), 3, 2, 0, true⟩, ⟨(42197 / 11550), (1183 / 300), 8, 1, 0, true⟩, ⟨(12989 / 3600), (42197 / 11550), 3, 2, 1, true⟩, ⟨(42197 / 11550), (1183 / 300), 8, 1, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(1889 / 525), (42197 / 11550), 3, 2, 0, true⟩, ⟨(42197 / 11550), (1183 / 300), 8, 1, 0, true⟩, ⟨(1889 / 525), (42197 / 11550), 3, 2, 1, true⟩, ⟨(42197 / 11550), (1183 / 300), 8, 1, 1, true⟩]]
  weight := ![4, 4, 4, 4, 1, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 3, 1]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1811 / 2700)
  high := (151 / 225)

theorem sixPhase011_verified : sixPhase011.Verified ((4805081 / 4914000) : ℚ) := by
  decide +kernel

theorem sixPhase011_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1811 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((151 / 225) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase011_verified hl hr p src prof mono hzero).trans
    (show (((4805081 / 4914000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase011, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase012 : SixPhaseCertificate 23 41 8 1 where
  rows := ![.basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(34 / 45), (291 / 385), 6, 7, 0, true⟩, ⟨(291 / 385), (137197 / 178200), 7, 6, 0, true⟩, ⟨(137197 / 178200), (58627 / 74250), 8, 5, 0, true⟩, ⟨(58627 / 74250), (3559 / 4500), 9, 4, 0, true⟩, ⟨(3559 / 4500), (29614 / 37125), 2, 10, 0, true⟩, ⟨(29614 / 37125), (2159 / 2700), 9, 4, 0, true⟩, ⟨(2159 / 2700), (72323 / 89100), 3, 9, 0, true⟩, ⟨(72323 / 89100), (98513 / 118800), 4, 8, 0, true⟩, ⟨(98513 / 118800), (6031 / 7200), 5, 7, 0, true⟩, ⟨(34 / 45), (291 / 385), 6, 7, 1, true⟩, ⟨(291 / 385), (137197 / 178200), 7, 6, 1, true⟩, ⟨(137197 / 178200), (58627 / 74250), 8, 5, 1, true⟩, ⟨(58627 / 74250), (3559 / 4500), 9, 4, 1, true⟩, ⟨(3559 / 4500), (29614 / 37125), 2, 10, 1, true⟩, ⟨(29614 / 37125), (2159 / 2700), 9, 4, 1, true⟩, ⟨(2159 / 2700), (72323 / 89100), 3, 9, 1, true⟩, ⟨(72323 / 89100), (98513 / 118800), 4, 8, 1, true⟩, ⟨(98513 / 118800), (6031 / 7200), 5, 7, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 22 1 3 (by decide) 4 ![⟨(1309 / 600), (98513 / 44550), 4, 3, 0, true⟩, ⟨(98513 / 44550), (24457 / 10800), 7, 2, 0, true⟩, ⟨(1309 / 600), (98513 / 44550), 4, 3, 1, true⟩, ⟨(98513 / 44550), (24457 / 10800), 7, 2, 1, true⟩], .reduced 1 5 5 (by decide) 6 ![⟨(3247 / 900), (72323 / 19800), 3, 2, 0, true⟩, ⟨(72323 / 19800), (58627 / 14850), 8, 1, 0, true⟩, ⟨(3559 / 900), (29614 / 7425), 2, 2, 0, true⟩, ⟨(3247 / 900), (72323 / 19800), 3, 2, 1, true⟩, ⟨(72323 / 19800), (58627 / 14850), 8, 1, 1, true⟩, ⟨(3559 / 900), (29614 / 7425), 2, 2, 1, true⟩], .basic (.sublevel [31, 31] 12), .basic (.window [5, 9, 14]), .basic (.window [9, 14, 23, 31])]
  weight := ![1, (8 / 7), (8 / 7), (8 / 7), (5 / 7), (5 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 2, 1, 1, 1, 1, (3 / 7), 1, (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (151 / 225)
  high := (1813 / 2700)

theorem sixPhase012_verified : sixPhase012.Verified ((1022113 / 1029600) : ℚ) := by
  decide +kernel

theorem sixPhase012_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((151 / 225) : ℚ) : ℝ)≤A) (hr : A≤(((1813 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase012_verified hl hr p src prof mono hzero).trans
    (show (((1022113 / 1029600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase012, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase013 : SixPhaseCertificate 23 41 8 1 where
  rows := ![.basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(407 / 540), (2036 / 2695), 6, 7, 0, true⟩, ⟨(2036 / 2695), (479881 / 623700), 7, 6, 0, true⟩, ⟨(479881 / 623700), (205021 / 259875), 8, 5, 0, true⟩, ⟨(205021 / 259875), (12457 / 15750), 9, 4, 0, true⟩, ⟨(12457 / 15750), (207269 / 259875), 2, 10, 0, true⟩, ⟨(207269 / 259875), (2519 / 3150), 9, 4, 0, true⟩, ⟨(2519 / 3150), (253079 / 311850), 3, 9, 0, true⟩, ⟨(253079 / 311850), (344699 / 415800), 4, 8, 0, true⟩, ⟨(344699 / 415800), (1003 / 1200), 5, 7, 0, true⟩, ⟨(407 / 540), (2036 / 2695), 6, 7, 1, true⟩, ⟨(2036 / 2695), (479881 / 623700), 7, 6, 1, true⟩, ⟨(479881 / 623700), (205021 / 259875), 8, 5, 1, true⟩, ⟨(205021 / 259875), (12457 / 15750), 9, 4, 1, true⟩, ⟨(12457 / 15750), (207269 / 259875), 2, 10, 1, true⟩, ⟨(207269 / 259875), (2519 / 3150), 9, 4, 1, true⟩, ⟨(2519 / 3150), (253079 / 311850), 3, 9, 1, true⟩, ⟨(253079 / 311850), (344699 / 415800), 4, 8, 1, true⟩, ⟨(344699 / 415800), (1003 / 1200), 5, 7, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 22 1 3 (by decide) 4 ![⟨(47101 / 21600), (344699 / 155925), 4, 3, 0, true⟩, ⟨(344699 / 155925), (12223 / 5400), 7, 2, 0, true⟩, ⟨(47101 / 21600), (344699 / 155925), 4, 3, 1, true⟩, ⟨(344699 / 155925), (12223 / 5400), 7, 2, 1, true⟩], .reduced 1 5 5 (by decide) 6 ![⟨(1443 / 400), (253079 / 69300), 3, 2, 0, true⟩, ⟨(253079 / 69300), (205021 / 51975), 8, 1, 0, true⟩, ⟨(12457 / 3150), (207269 / 51975), 2, 2, 0, true⟩, ⟨(1443 / 400), (253079 / 69300), 3, 2, 1, true⟩, ⟨(253079 / 69300), (205021 / 51975), 8, 1, 1, true⟩, ⟨(12457 / 3150), (207269 / 51975), 2, 2, 1, true⟩], .basic (.sublevel [23, 31] 5), .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14])]
  weight := ![1, (8 / 7), (8 / 7), (8 / 7), (8 / 7), (5 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 2, 1, 1, 1, 1, (1 / 7), (3 / 7), (8 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1813 / 2700)
  high := (907 / 1350)

theorem sixPhase013_verified : sixPhase013.Verified ((341987 / 343200) : ℚ) := by
  decide +kernel

theorem sixPhase013_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1813 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((907 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase013_verified hl hr p src prof mono hzero).trans
    (show (((341987 / 343200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase013, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase014 : SixPhaseCertificate 21 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 30 31), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(203 / 270), (37 / 49), 6, 7, 0, true⟩, ⟨(37 / 49), (5813 / 7560), 7, 6, 0, true⟩, ⟨(5813 / 7560), (2483 / 3150), 8, 5, 0, true⟩, ⟨(2483 / 3150), (1661 / 2100), 9, 4, 0, true⟩, ⟨(1661 / 2100), (1256 / 1575), 2, 10, 0, true⟩, ⟨(1256 / 1575), (3023 / 3780), 9, 4, 0, true⟩, ⟨(3023 / 3780), (3067 / 3780), 3, 9, 0, true⟩, ⟨(3067 / 3780), (4177 / 5040), 4, 8, 0, true⟩, ⟨(4177 / 5040), (1201 / 1440), 5, 7, 0, true⟩, ⟨(203 / 270), (37 / 49), 6, 7, 1, true⟩, ⟨(37 / 49), (5813 / 7560), 7, 6, 1, true⟩, ⟨(5813 / 7560), (2483 / 3150), 8, 5, 1, true⟩, ⟨(2483 / 3150), (1661 / 2100), 9, 4, 1, true⟩, ⟨(1661 / 2100), (1256 / 1575), 2, 10, 1, true⟩, ⟨(1256 / 1575), (3023 / 3780), 9, 4, 1, true⟩, ⟨(3023 / 3780), (3067 / 3780), 3, 9, 1, true⟩, ⟨(3067 / 3780), (4177 / 5040), 4, 8, 1, true⟩, ⟨(4177 / 5040), (1201 / 1440), 5, 7, 1, true⟩], .reduced 8 1 4 (by decide) 0 ![], .reduced 10 1 4 (by decide) 4 ![⟨(34423 / 10800), (227 / 70), 9, 1, 0, true⟩, ⟨(227 / 70), (157 / 48), 4, 2, 0, true⟩, ⟨(34423 / 10800), (227 / 70), 9, 1, 1, true⟩, ⟨(227 / 70), (157 / 48), 4, 2, 1, true⟩], .reduced 17 1 3 (by decide) 4 ![⟨(4679 / 1800), (1661 / 630), 6, 2, 0, true⟩, ⟨(1661 / 630), (2512 / 945), 2, 3, 0, true⟩, ⟨(4679 / 1800), (1661 / 630), 6, 2, 1, true⟩, ⟨(1661 / 630), (2512 / 945), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(23539 / 10800), (4177 / 1890), 4, 3, 0, true⟩, ⟨(4177 / 1890), (181 / 80), 7, 2, 0, true⟩, ⟨(23539 / 10800), (4177 / 1890), 4, 3, 1, true⟩, ⟨(4177 / 1890), (181 / 80), 7, 2, 1, true⟩], .reduced 0 6 5 (by decide) 6 ![⟨(6493 / 1800), (3067 / 840), 3, 2, 0, true⟩, ⟨(3067 / 840), (2483 / 630), 8, 1, 0, true⟩, ⟨(1661 / 420), (1256 / 315), 2, 2, 0, true⟩, ⟨(6493 / 1800), (3067 / 840), 3, 2, 1, true⟩, ⟨(3067 / 840), (2483 / 630), 8, 1, 1, true⟩, ⟨(1661 / 420), (1256 / 315), 2, 2, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(6493 / 1800), (3067 / 840), 3, 2, 0, true⟩, ⟨(3067 / 840), (5557 / 1440), 8, 1, 0, true⟩, ⟨(6493 / 1800), (3067 / 840), 3, 2, 1, true⟩, ⟨(3067 / 840), (5557 / 1440), 8, 1, 1, true⟩], .basic (.sublevel [30, 31] 12), .basic (.window [5, 9, 14]), .basic (.sublevel [31, 31, 39] 3), .basic (.window [0, 5, 23]), .basic (.window [0, 23, 23, 31])]
  weight := ![(4 / 11), (4 / 11), 1, (6 / 11), (6 / 11), (5 / 11), (5 / 11), (1 / 11), (20 / 11), (9 / 11), (6 / 11), (6 / 11), (6 / 11), 1, (5 / 11), (6 / 11), (1 / 11), (6 / 11), (2 / 11), (1 / 11), (5 / 11)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (907 / 1350)
  high := (121 / 180)

theorem sixPhase014_verified : sixPhase014.Verified ((20359663 / 21621600) : ℚ) := by
  decide +kernel

theorem sixPhase014_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((907 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((121 / 180) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase014_verified hl hr p src prof mono hzero).trans
    (show (((20359663 / 21621600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase014, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
