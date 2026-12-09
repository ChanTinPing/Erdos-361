import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase000 : SixPhaseCertificate 30 42 8 1 where
  rows := ![.basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 31 32), .basic (.span 41), .basic (.endpointHigh 41 11 3), .basic (.phase 0 1 6 (by decide)), .reduced 22 1 3 (by decide) 4 ![⟨(79 / 36), (691907 / 311850), 4, 3, 0, true⟩, ⟨(691907 / 311850), (24589 / 10800), 7, 2, 0, true⟩, ⟨(79 / 36), (691907 / 311850), 4, 3, 1, true⟩, ⟨(691907 / 311850), (24589 / 10800), 7, 2, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(13 / 9), (507497 / 346500), 3, 5, 0, true⟩, ⟨(507497 / 346500), (1245137 / 831600), 5, 4, 0, true⟩, ⟨(1245137 / 831600), (32969 / 21600), 7, 3, 0, true⟩, ⟨(13 / 9), (507497 / 346500), 3, 5, 1, true⟩, ⟨(507497 / 346500), (1245137 / 831600), 5, 4, 1, true⟩, ⟨(1245137 / 831600), (32969 / 21600), 7, 3, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(65 / 18), (507497 / 138600), 3, 2, 0, true⟩, ⟨(507497 / 138600), (24901 / 6300), 8, 1, 0, true⟩, ⟨(24901 / 6300), (207646 / 51975), 2, 2, 0, true⟩, ⟨(65 / 18), (507497 / 138600), 3, 2, 1, true⟩, ⟨(507497 / 138600), (24901 / 6300), 8, 1, 1, true⟩, ⟨(24901 / 6300), (207646 / 51975), 2, 2, 1, true⟩], .basic (.sublevel [27, 32] 9), .basic (.window [5, 9, 14]), .basic (.window [9, 14, 23, 32])]
  weight := ![1, (5 / 7), (5 / 7), (5 / 7), (5 / 7), (5 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (3 / 7), (3 / 7), (3 / 7), (3 / 7), (3 / 7), (115 / 784), (669 / 784), 1, 1, 1, 1, 1, (3 / 7), 1, (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2 / 3)
  high := (1801 / 2700)

theorem sixPhase000_verified : sixPhase000.Verified ((1596809 / 1663200) : ℚ) := by
  decide +kernel

theorem sixPhase000_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2 / 3) : ℚ) : ℝ)≤A) (hr : A≤(((1801 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase000_verified hl hr p src prof mono hzero).trans
    (show (((1596809 / 1663200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase000, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase001 : SixPhaseCertificate 35 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 31 32), .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 16 1 4 (by decide) 0 ![], .reduced 22 1 3 (by decide) 4 ![⟨(47377 / 21600), (345857 / 155925), 4, 3, 0, true⟩, ⟨(345857 / 155925), (12289 / 5400), 7, 2, 0, true⟩, ⟨(47377 / 21600), (345857 / 155925), 4, 3, 1, true⟩, ⟨(345857 / 155925), (12289 / 5400), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(10202 / 4725), (23677 / 10800), 4, 3, 0, true⟩, ⟨(10202 / 4725), (23677 / 10800), 4, 3, 1, true⟩], .reduced 25 1 2 (by decide) 4 ![⟨(20987 / 10800), (12451 / 6300), 5, 3, 0, true⟩, ⟨(12451 / 6300), (207617 / 103950), 2, 4, 0, true⟩, ⟨(20987 / 10800), (12451 / 6300), 5, 3, 1, true⟩, ⟨(12451 / 6300), (207617 / 103950), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(974 / 675), (253697 / 173250), 3, 5, 0, true⟩, ⟨(253697 / 173250), (622337 / 415800), 5, 4, 0, true⟩, ⟨(622337 / 415800), (16469 / 10800), 7, 3, 0, true⟩, ⟨(974 / 675), (253697 / 173250), 3, 5, 1, true⟩, ⟨(253697 / 173250), (622337 / 415800), 5, 4, 1, true⟩, ⟨(622337 / 415800), (16469 / 10800), 7, 3, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(4333 / 1200), (253697 / 69300), 3, 2, 0, true⟩, ⟨(253697 / 69300), (12451 / 3150), 8, 1, 0, true⟩, ⟨(12451 / 3150), (207617 / 51975), 2, 2, 0, true⟩, ⟨(4333 / 1200), (253697 / 69300), 3, 2, 1, true⟩, ⟨(253697 / 69300), (12451 / 3150), 8, 1, 1, true⟩, ⟨(12451 / 3150), (207617 / 51975), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(4333 / 1200), (253697 / 69300), 3, 2, 0, true⟩, ⟨(253697 / 69300), (21299 / 5400), 8, 1, 0, true⟩, ⟨(4333 / 1200), (253697 / 69300), 3, 2, 1, true⟩, ⟨(253697 / 69300), (21299 / 5400), 8, 1, 1, true⟩], .basic (.sublevel [27, 32] 9), .basic (.window [5, 9, 14])]
  weight := ![(1 / 2), (1 / 2), (1 / 2), (3 / 2), (1 / 2), 1, 1, 1, 1, (1 / 2), (1 / 2), 1, (1 / 2), 1, 1, 1, 1, 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (3 / 2), 1, (1 / 2), (3 / 2), (1 / 2), (1 / 2), 1, 1, 1, (1 / 2), (1 / 2), 1]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1801 / 2700)
  high := (901 / 1350)

theorem sixPhase001_verified : sixPhase001.Verified ((144841 / 151200) : ℚ) := by
  decide +kernel

theorem sixPhase001_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1801 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((901 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase001_verified hl hr p src prof mono hzero).trans
    (show (((144841 / 151200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase001, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase002 : SixPhaseCertificate 35 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 31 32), .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 22 1 3 (by decide) 4 ![⟨(23677 / 10800), (230507 / 103950), 4, 3, 0, true⟩, ⟨(230507 / 103950), (8189 / 3600), 7, 2, 0, true⟩, ⟨(23677 / 10800), (230507 / 103950), 4, 3, 1, true⟩, ⟨(230507 / 103950), (8189 / 3600), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(3401 / 1575), (1753 / 800), 4, 3, 0, true⟩, ⟨(3401 / 1575), (1753 / 800), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(10487 / 5400), (2767 / 1400), 5, 3, 0, true⟩, ⟨(2767 / 1400), (34598 / 17325), 2, 4, 0, true⟩, ⟨(10487 / 5400), (2767 / 1400), 5, 3, 1, true⟩, ⟨(2767 / 1400), (34598 / 17325), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(973 / 675), (169097 / 115500), 3, 5, 0, true⟩, ⟨(169097 / 115500), (414737 / 277200), 5, 4, 0, true⟩, ⟨(414737 / 277200), (10969 / 7200), 7, 3, 0, true⟩, ⟨(973 / 675), (169097 / 115500), 3, 5, 1, true⟩, ⟨(169097 / 115500), (414737 / 277200), 5, 4, 1, true⟩, ⟨(414737 / 277200), (10969 / 7200), 7, 3, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(6499 / 1800), (169097 / 46200), 3, 2, 0, true⟩, ⟨(169097 / 46200), (2767 / 700), 8, 1, 0, true⟩, ⟨(2767 / 700), (69196 / 17325), 2, 2, 0, true⟩, ⟨(6499 / 1800), (169097 / 46200), 3, 2, 1, true⟩, ⟨(169097 / 46200), (2767 / 700), 8, 1, 1, true⟩, ⟨(2767 / 700), (69196 / 17325), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(6499 / 1800), (169097 / 46200), 3, 2, 0, true⟩, ⟨(169097 / 46200), (4733 / 1200), 8, 1, 0, true⟩, ⟨(6499 / 1800), (169097 / 46200), 3, 2, 1, true⟩, ⟨(169097 / 46200), (4733 / 1200), 8, 1, 1, true⟩], .reduced 2 7 5 (by decide) 4 ![⟨(15103 / 4200), (169097 / 46200), 3, 2, 0, true⟩, ⟨(169097 / 46200), (4733 / 1200), 8, 1, 0, true⟩, ⟨(15103 / 4200), (169097 / 46200), 3, 2, 1, true⟩, ⟨(169097 / 46200), (4733 / 1200), 8, 1, 1, true⟩], .basic (.sublevel [27, 32] 9), .basic (.window [5, 9, 14])]
  weight := ![1, 1, 1, (11 / 6), (1 / 6), (7 / 6), (7 / 6), (7 / 6), (7 / 6), (1 / 6), (1 / 6), (1 / 6), 1, 1, 1, 1, 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), 2, 1, (11 / 6), (5 / 6), (5 / 6), 1, 1, 1, 1, (5 / 6), (1 / 6), (1 / 2), (5 / 6)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (901 / 1350)
  high := (601 / 900)

theorem sixPhase002_verified : sixPhase002.Verified ((453647 / 475200) : ℚ) := by
  decide +kernel

theorem sixPhase002_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((901 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((601 / 900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase002_verified hl hr p src prof mono hzero).trans
    (show (((453647 / 475200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase002, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase003 : SixPhaseCertificate 33 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 31 32), .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 17 1 3 (by decide) 4 ![⟨(9391 / 3600), (12452 / 4725), 6, 2, 0, true⟩, ⟨(12452 / 4725), (37738 / 14175), 2, 3, 0, true⟩, ⟨(9391 / 3600), (12452 / 4725), 6, 2, 1, true⟩, ⟨(12452 / 4725), (37738 / 14175), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(1753 / 800), (31424 / 14175), 4, 3, 0, true⟩, ⟨(31424 / 14175), (6139 / 2700), 7, 2, 0, true⟩, ⟨(1753 / 800), (31424 / 14175), 4, 3, 1, true⟩, ⟨(31424 / 14175), (6139 / 2700), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(10204 / 4725), (11827 / 5400), 4, 3, 0, true⟩, ⟨(10204 / 4725), (11827 / 5400), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(2329 / 1200), (3113 / 1575), 5, 3, 0, true⟩, ⟨(3113 / 1575), (18869 / 9450), 2, 4, 0, true⟩, ⟨(2329 / 1200), (3113 / 1575), 5, 3, 1, true⟩, ⟨(3113 / 1575), (18869 / 9450), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(36 / 25), (11527 / 7875), 3, 5, 0, true⟩, ⟨(11527 / 7875), (28267 / 18900), 5, 4, 0, true⟩, ⟨(28267 / 18900), (8219 / 5400), 7, 3, 0, true⟩, ⟨(36 / 25), (11527 / 7875), 3, 5, 1, true⟩, ⟨(11527 / 7875), (28267 / 18900), 5, 4, 1, true⟩, ⟨(28267 / 18900), (8219 / 5400), 7, 3, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(12997 / 3600), (11527 / 3150), 3, 2, 0, true⟩, ⟨(11527 / 3150), (6226 / 1575), 8, 1, 0, true⟩, ⟨(6226 / 1575), (18869 / 4725), 2, 2, 0, true⟩, ⟨(12997 / 3600), (11527 / 3150), 3, 2, 1, true⟩, ⟨(11527 / 3150), (6226 / 1575), 8, 1, 1, true⟩, ⟨(6226 / 1575), (18869 / 4725), 2, 2, 1, true⟩], .reduced 1 6 5 (by decide) 6 ![⟨(1888 / 525), (11527 / 3150), 3, 2, 0, true⟩, ⟨(11527 / 3150), (6226 / 1575), 8, 1, 0, true⟩, ⟨(6226 / 1575), (18869 / 4725), 2, 2, 0, true⟩, ⟨(1888 / 525), (11527 / 3150), 3, 2, 1, true⟩, ⟨(11527 / 3150), (6226 / 1575), 8, 1, 1, true⟩, ⟨(6226 / 1575), (18869 / 4725), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(12997 / 3600), (11527 / 3150), 3, 2, 0, true⟩, ⟨(11527 / 3150), (10649 / 2700), 8, 1, 0, true⟩, ⟨(12997 / 3600), (11527 / 3150), 3, 2, 1, true⟩, ⟨(11527 / 3150), (10649 / 2700), 8, 1, 1, true⟩], .basic (.phase 7 2 5 (by decide)), .basic (.sublevel [27, 32] 9), .basic (.window [5, 9, 14])]
  weight := ![(5 / 4), (5 / 4), (5 / 4), 2, (5 / 4), (5 / 4), (5 / 4), (5 / 4), 1, 1, 1, 1, 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (9 / 4), 1, (1 / 4), 2, 1, 1, 1, 1, 1, (3 / 4), (1 / 4), (5 / 4), (1 / 4), (1 / 2), (3 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (601 / 900)
  high := (451 / 675)

theorem sixPhase003_verified : sixPhase003.Verified ((2710511 / 2851200) : ℚ) := by
  decide +kernel

theorem sixPhase003_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((601 / 900) : ℚ) : ℝ)≤A) (hr : A≤(((451 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase003_verified hl hr p src prof mono hzero).trans
    (show (((2710511 / 2851200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase003, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase004 : SixPhaseCertificate 29 42 8 1 where
  rows := ![.basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.span 41), .basic (.phase 0 1 6 (by decide)), .reduced 8 1 5 (by decide) 0 ![], .reduced 17 1 3 (by decide) 4 ![⟨(2347 / 900), (4981 / 1890), 6, 2, 0, true⟩, ⟨(4981 / 1890), (83012 / 31185), 2, 3, 0, true⟩, ⟨(2347 / 900), (4981 / 1890), 6, 2, 1, true⟩, ⟨(4981 / 1890), (83012 / 31185), 2, 3, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(11827 / 5400), (138227 / 62370), 4, 3, 0, true⟩, ⟨(138227 / 62370), (4909 / 2160), 7, 2, 0, true⟩, ⟨(11827 / 5400), (138227 / 62370), 4, 3, 1, true⟩, ⟨(138227 / 62370), (4909 / 2160), 7, 2, 1, true⟩], .reduced 23 1 3 (by decide) 2 ![⟨(2041 / 945), (9457 / 4320), 4, 3, 0, true⟩, ⟨(2041 / 945), (9457 / 4320), 4, 3, 1, true⟩], .reduced 24 1 3 (by decide) 0 ![], .reduced 25 1 2 (by decide) 4 ![⟨(5237 / 2700), (4981 / 2520), 5, 3, 0, true⟩, ⟨(4981 / 2520), (20753 / 10395), 2, 4, 0, true⟩, ⟨(5237 / 2700), (4981 / 2520), 5, 3, 1, true⟩, ⟨(4981 / 2520), (20753 / 10395), 2, 4, 1, true⟩], .reduced 31 1 2 (by decide) 6 ![⟨(1007 / 700), (101417 / 69300), 3, 5, 0, true⟩, ⟨(101417 / 69300), (248657 / 166320), 5, 4, 0, true⟩, ⟨(248657 / 166320), (6569 / 4320), 7, 3, 0, true⟩, ⟨(1007 / 700), (101417 / 69300), 3, 5, 1, true⟩, ⟨(101417 / 69300), (248657 / 166320), 5, 4, 1, true⟩, ⟨(248657 / 166320), (6569 / 4320), 7, 3, 1, true⟩], .early 40, .reduced 1 5 5 (by decide) 6 ![⟨(361 / 100), (101417 / 27720), 3, 2, 0, true⟩, ⟨(101417 / 27720), (4981 / 1260), 8, 1, 0, true⟩, ⟨(4981 / 1260), (41506 / 10395), 2, 2, 0, true⟩, ⟨(361 / 100), (101417 / 27720), 3, 2, 1, true⟩, ⟨(101417 / 27720), (4981 / 1260), 8, 1, 1, true⟩, ⟨(4981 / 1260), (41506 / 10395), 2, 2, 1, true⟩], .reduced 1 7 5 (by decide) 6 ![⟨(1007 / 280), (101417 / 27720), 3, 2, 0, true⟩, ⟨(101417 / 27720), (4981 / 1260), 8, 1, 0, true⟩, ⟨(4981 / 1260), (41506 / 10395), 2, 2, 0, true⟩, ⟨(1007 / 280), (101417 / 27720), 3, 2, 1, true⟩, ⟨(101417 / 27720), (4981 / 1260), 8, 1, 1, true⟩, ⟨(4981 / 1260), (41506 / 10395), 2, 2, 1, true⟩], .reduced 2 4 5 (by decide) 4 ![⟨(361 / 100), (101417 / 27720), 3, 2, 0, true⟩, ⟨(101417 / 27720), (8519 / 2160), 8, 1, 0, true⟩, ⟨(361 / 100), (101417 / 27720), 3, 2, 1, true⟩, ⟨(101417 / 27720), (8519 / 2160), 8, 1, 1, true⟩], .basic (.sublevel [32, 32] 14), .basic (.window [5, 9, 14])]
  weight := ![(5 / 4), (5 / 4), (5 / 4), 2, (1 / 2), (7 / 4), (7 / 4), (7 / 4), (7 / 4), 1, 1, 1, 1, 1, (9 / 4), 1, (1 / 4), (1 / 4), 2, 1, 1, 1, 1, 1, (3 / 4), (1 / 4), (5 / 4), (1 / 2), (3 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (451 / 675)
  high := (361 / 540)

theorem sixPhase004_verified : sixPhase004.Verified ((9446807 / 9979200) : ℚ) := by
  decide +kernel

theorem sixPhase004_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((451 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((361 / 540) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase004_verified hl hr p src prof mono hzero).trans
    (show (((9446807 / 9979200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase004, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
