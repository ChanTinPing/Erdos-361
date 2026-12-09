import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase015 : SixPhaseCertificate 29 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 37 38), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(3 / 4), (2034 / 2695), 6, 7, 0, true⟩, ⟨(2034 / 2695), (119816 / 155925), 7, 6, 0, true⟩, ⟨(119816 / 155925), (204674 / 259875), 8, 5, 0, true⟩, ⟨(204674 / 259875), (6229 / 7875), 9, 4, 0, true⟩, ⟨(6229 / 7875), (207211 / 259875), 2, 10, 0, true⟩, ⟨(207211 / 259875), (3779 / 4725), 9, 4, 0, true⟩, ⟨(3779 / 4725), (126488 / 155925), 3, 9, 0, true⟩, ⟨(126488 / 155925), (172253 / 207900), 4, 8, 0, true⟩, ⟨(172253 / 207900), (749 / 900), 5, 7, 0, true⟩, ⟨(3 / 4), (2034 / 2695), 6, 7, 1, true⟩, ⟨(2034 / 2695), (119816 / 155925), 7, 6, 1, true⟩, ⟨(119816 / 155925), (204674 / 259875), 8, 5, 1, true⟩, ⟨(204674 / 259875), (6229 / 7875), 9, 4, 1, true⟩, ⟨(6229 / 7875), (207211 / 259875), 2, 10, 1, true⟩, ⟨(207211 / 259875), (3779 / 4725), 9, 4, 1, true⟩, ⟨(3779 / 4725), (126488 / 155925), 3, 9, 1, true⟩, ⟨(126488 / 155925), (172253 / 207900), 4, 8, 1, true⟩, ⟨(172253 / 207900), (749 / 900), 5, 7, 1, true⟩], .reduced 5 1 5 (by decide) 4 ![⟨(2597 / 720), (63244 / 17325), 3, 2, 0, true⟩, ⟨(63244 / 17325), (1993 / 540), 8, 1, 0, true⟩, ⟨(2597 / 720), (63244 / 17325), 3, 2, 1, true⟩, ⟨(63244 / 17325), (1993 / 540), 8, 1, 1, true⟩], .reduced 8 1 4 (by decide) 0 ![], .reduced 9 1 4 (by decide) 2 ![⟨(157 / 48), (172253 / 51975), 4, 2, 0, true⟩, ⟨(157 / 48), (172253 / 51975), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(4589 / 1440), (5108 / 1575), 9, 1, 0, true⟩, ⟨(5108 / 1575), (883 / 270), 4, 2, 0, true⟩, ⟨(4589 / 1440), (5108 / 1575), 9, 1, 1, true⟩, ⟨(5108 / 1575), (883 / 270), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(3137 / 1440), (344506 / 155925), 4, 3, 0, true⟩, ⟨(344506 / 155925), (3053 / 1350), 7, 2, 0, true⟩, ⟨(3137 / 1440), (344506 / 155925), 4, 3, 1, true⟩, ⟨(344506 / 155925), (3053 / 1350), 7, 2, 1, true⟩], .reduced 25 1 2 (by decide) 4 ![⟨(1387 / 720), (6229 / 3150), 5, 3, 0, true⟩, ⟨(6229 / 3150), (207211 / 103950), 2, 4, 0, true⟩, ⟨(1387 / 720), (6229 / 3150), 5, 3, 1, true⟩, ⟨(6229 / 3150), (207211 / 103950), 2, 4, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(2597 / 720), (63244 / 17325), 3, 2, 0, true⟩, ⟨(63244 / 17325), (3473 / 900), 8, 1, 0, true⟩, ⟨(2597 / 720), (63244 / 17325), 3, 2, 1, true⟩, ⟨(63244 / 17325), (3473 / 900), 8, 1, 1, true⟩], .basic (.sublevel [29, 31] 11), .basic (.sublevel [31, 31] 13), .basic (.window [0, 14, 14]), .basic (.window [9, 14, 23, 31])]
  weight := ![1, 1, (9 / 7), (1 / 7), (6 / 7), (6 / 7), (6 / 7), (5 / 7), (6 / 7), (6 / 7), (6 / 7), (8 / 7), (6 / 7), (3 / 7), (1 / 7), (2 / 7), 2, 1, (2 / 7), 1, (6 / 7), 1, 1, (1 / 7), 1, (1 / 7), (2 / 7), 1, (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (121 / 180)
  high := (454 / 675)

theorem sixPhase015_verified : sixPhase015.Verified ((74511881 / 75675600) : ℚ) := by
  decide +kernel

theorem sixPhase015_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((121 / 180) : ℚ) : ℝ)≤A) (hr : A≤(((454 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase015_verified hl hr p src prof mono hzero).trans
    (show (((74511881 / 75675600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase015, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase016 : SixPhaseCertificate 30 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.mono 37 38), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(101 / 135), (2033 / 2695), 6, 7, 0, true⟩, ⟨(2033 / 2695), (957911 / 1247400), 7, 6, 0, true⟩, ⟨(957911 / 1247400), (409001 / 519750), 8, 5, 0, true⟩, ⟨(409001 / 519750), (24917 / 31500), 9, 4, 0, true⟩, ⟨(24917 / 31500), (207182 / 259875), 2, 10, 0, true⟩, ⟨(207182 / 259875), (5039 / 6300), 9, 4, 0, true⟩, ⟨(5039 / 6300), (505849 / 623700), 3, 9, 0, true⟩, ⟨(505849 / 623700), (688819 / 831600), 4, 8, 0, true⟩, ⟨(688819 / 831600), (1993 / 2400), 5, 7, 0, true⟩, ⟨(101 / 135), (2033 / 2695), 6, 7, 1, true⟩, ⟨(2033 / 2695), (957911 / 1247400), 7, 6, 1, true⟩, ⟨(957911 / 1247400), (409001 / 519750), 8, 5, 1, true⟩, ⟨(409001 / 519750), (24917 / 31500), 9, 4, 1, true⟩, ⟨(24917 / 31500), (207182 / 259875), 2, 10, 1, true⟩, ⟨(207182 / 259875), (5039 / 6300), 9, 4, 1, true⟩, ⟨(5039 / 6300), (505849 / 623700), 3, 9, 1, true⟩, ⟨(505849 / 623700), (688819 / 831600), 4, 8, 1, true⟩, ⟨(688819 / 831600), (1993 / 2400), 5, 7, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 5 1 5 (by decide) 4 ![⟨(541 / 150), (505849 / 138600), 3, 2, 0, true⟩, ⟨(505849 / 138600), (15943 / 4320), 8, 1, 0, true⟩, ⟨(541 / 150), (505849 / 138600), 3, 2, 1, true⟩, ⟨(505849 / 138600), (15943 / 4320), 8, 1, 1, true⟩], .reduced 9 1 4 (by decide) 2 ![⟨(883 / 270), (688819 / 207900), 4, 2, 0, true⟩, ⟨(883 / 270), (688819 / 207900), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(8603 / 2700), (10217 / 3150), 9, 1, 0, true⟩, ⟨(10217 / 3150), (7063 / 2160), 4, 2, 0, true⟩, ⟨(8603 / 2700), (10217 / 3150), 9, 1, 1, true⟩, ⟨(10217 / 3150), (7063 / 2160), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(5879 / 2700), (688819 / 311850), 4, 3, 0, true⟩, ⟨(688819 / 311850), (24413 / 10800), 7, 2, 0, true⟩, ⟨(5879 / 2700), (688819 / 311850), 4, 3, 1, true⟩, ⟨(688819 / 311850), (24413 / 10800), 7, 2, 1, true⟩], .reduced 25 1 2 (by decide) 4 ![⟨(2599 / 1350), (24917 / 12600), 5, 3, 0, true⟩, ⟨(24917 / 12600), (103591 / 51975), 2, 4, 0, true⟩, ⟨(2599 / 1350), (24917 / 12600), 5, 3, 1, true⟩, ⟨(24917 / 12600), (103591 / 51975), 2, 4, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(541 / 150), (505849 / 138600), 3, 2, 0, true⟩, ⟨(505849 / 138600), (3087 / 800), 8, 1, 0, true⟩, ⟨(541 / 150), (505849 / 138600), 3, 2, 1, true⟩, ⟨(505849 / 138600), (3087 / 800), 8, 1, 1, true⟩], .basic (.sublevel [29, 31] 11), .basic (.sublevel [31, 31] 13), .basic (.window [0, 14, 14]), .basic (.window [9, 14, 23, 31])]
  weight := ![1, 1, 1, (9 / 7), (1 / 7), (6 / 7), (6 / 7), (6 / 7), (5 / 7), (6 / 7), (6 / 7), (6 / 7), (8 / 7), (6 / 7), (3 / 7), (1 / 7), (2 / 7), 2, 1, 1, (2 / 7), (6 / 7), 1, 1, (1 / 7), 1, (1 / 7), (2 / 7), 1, (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (454 / 675)
  high := (1817 / 2700)

theorem sixPhase016_verified : sixPhase016.Verified ((24838351 / 25225200) : ℚ) := by
  decide +kernel

theorem sixPhase016_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((454 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((1817 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase016_verified hl hr p src prof mono hzero).trans
    (show (((24838351 / 25225200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase016, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase017 : SixPhaseCertificate 25 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 2 3), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(403 / 540), (2032 / 2695), 6, 7, 0, true⟩, ⟨(2032 / 2695), (53183 / 69300), 7, 6, 0, true⟩, ⟨(53183 / 69300), (22703 / 28875), 8, 5, 0, true⟩, ⟨(22703 / 28875), (4153 / 5250), 9, 4, 0, true⟩, ⟨(4153 / 5250), (23017 / 28875), 2, 10, 0, true⟩, ⟨(23017 / 28875), (7559 / 9450), 9, 4, 0, true⟩, ⟨(7559 / 9450), (28097 / 34650), 3, 9, 0, true⟩, ⟨(28097 / 34650), (1703 / 2100), 9, 4, 0, true⟩, ⟨(1703 / 2100), (38257 / 46200), 4, 8, 0, true⟩, ⟨(38257 / 46200), (2983 / 3600), 5, 7, 0, true⟩, ⟨(403 / 540), (2032 / 2695), 6, 7, 1, true⟩, ⟨(2032 / 2695), (53183 / 69300), 7, 6, 1, true⟩, ⟨(53183 / 69300), (22703 / 28875), 8, 5, 1, true⟩, ⟨(22703 / 28875), (4153 / 5250), 9, 4, 1, true⟩, ⟨(4153 / 5250), (23017 / 28875), 2, 10, 1, true⟩, ⟨(23017 / 28875), (7559 / 9450), 9, 4, 1, true⟩, ⟨(7559 / 9450), (28097 / 34650), 3, 9, 1, true⟩, ⟨(28097 / 34650), (1703 / 2100), 9, 4, 1, true⟩, ⟨(1703 / 2100), (38257 / 46200), 4, 8, 1, true⟩, ⟨(38257 / 46200), (2983 / 3600), 5, 7, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(7063 / 2160), (38257 / 11550), 4, 2, 0, true⟩, ⟨(7063 / 2160), (38257 / 11550), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(68813 / 21600), (1703 / 525), 9, 1, 0, true⟩, ⟨(1703 / 525), (1177 / 360), 4, 2, 0, true⟩, ⟨(68813 / 21600), (1703 / 525), 9, 1, 1, true⟩, ⟨(1703 / 525), (1177 / 360), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(47009 / 21600), (38257 / 17325), 4, 3, 0, true⟩, ⟨(38257 / 17325), (4067 / 1800), 7, 2, 0, true⟩, ⟨(47009 / 21600), (38257 / 17325), 4, 3, 1, true⟩, ⟨(38257 / 17325), (4067 / 1800), 7, 2, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(12983 / 3600), (28097 / 7700), 3, 2, 0, true⟩, ⟨(28097 / 7700), (13891 / 3600), 8, 1, 0, true⟩, ⟨(12983 / 3600), (28097 / 7700), 3, 2, 1, true⟩, ⟨(28097 / 7700), (13891 / 3600), 8, 1, 1, true⟩], .basic (.sublevel [21, 31] 3), .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [2, 31, 31, 31, 31])]
  weight := ![(6 / 7), (1 / 7), 1, 1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 1, 1, 2, 1, 1, 1, 1, 1, 1, (1 / 7), (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1817 / 2700)
  high := (101 / 150)

theorem sixPhase017_verified : sixPhase017.Verified ((712363 / 720720) : ℚ) := by
  decide +kernel

theorem sixPhase017_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1817 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((101 / 150) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase017_verified hl hr p src prof mono hzero).trans
    (show (((712363 / 720720) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase017, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase018 : SixPhaseCertificate 23 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 18 ![⟨(67 / 90), (2031 / 2695), 6, 7, 0, true⟩, ⟨(2031 / 2695), (956677 / 1247400), 7, 6, 0, true⟩, ⟨(956677 / 1247400), (408307 / 519750), 8, 5, 0, true⟩, ⟨(408307 / 519750), (24919 / 31500), 9, 4, 0, true⟩, ⟨(24919 / 31500), (207124 / 259875), 2, 10, 0, true⟩, ⟨(207124 / 259875), (15119 / 18900), 9, 4, 0, true⟩, ⟨(15119 / 18900), (505643 / 623700), 3, 9, 0, true⟩, ⟨(505643 / 623700), (10219 / 12600), 9, 4, 0, true⟩, ⟨(10219 / 12600), (5953 / 7200), 4, 8, 0, true⟩, ⟨(67 / 90), (2031 / 2695), 6, 7, 1, true⟩, ⟨(2031 / 2695), (956677 / 1247400), 7, 6, 1, true⟩, ⟨(956677 / 1247400), (408307 / 519750), 8, 5, 1, true⟩, ⟨(408307 / 519750), (24919 / 31500), 9, 4, 1, true⟩, ⟨(24919 / 31500), (207124 / 259875), 2, 10, 1, true⟩, ⟨(207124 / 259875), (15119 / 18900), 9, 4, 1, true⟩, ⟨(15119 / 18900), (505643 / 623700), 3, 9, 1, true⟩, ⟨(505643 / 623700), (10219 / 12600), 9, 4, 1, true⟩, ⟨(10219 / 12600), (5953 / 7200), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(1177 / 360), (688433 / 207900), 4, 2, 0, true⟩, ⟨(1177 / 360), (688433 / 207900), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(11467 / 3600), (10219 / 3150), 9, 1, 0, true⟩, ⟨(10219 / 3150), (7061 / 2160), 4, 2, 0, true⟩, ⟨(11467 / 3600), (10219 / 3150), 9, 1, 1, true⟩, ⟨(10219 / 3150), (7061 / 2160), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(7831 / 3600), (688433 / 311850), 4, 3, 0, true⟩, ⟨(688433 / 311850), (24391 / 10800), 7, 2, 0, true⟩, ⟨(7831 / 3600), (688433 / 311850), 4, 3, 1, true⟩, ⟨(688433 / 311850), (24391 / 10800), 7, 2, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(6491 / 1800), (505643 / 138600), 3, 2, 0, true⟩, ⟨(505643 / 138600), (27781 / 7200), 8, 1, 0, true⟩, ⟨(6491 / 1800), (505643 / 138600), 3, 2, 1, true⟩, ⟨(505643 / 138600), (27781 / 7200), 8, 1, 1, true⟩], .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [20, 31, 31, 31, 31, 31])]
  weight := ![(6 / 7), 1, 1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (101 / 150)
  high := (1819 / 2700)

theorem sixPhase018_verified : sixPhase018.Verified ((2137609 / 2162160) : ℚ) := by
  decide +kernel

theorem sixPhase018_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((101 / 150) : ℚ) : ℝ)≤A) (hr : A≤(((1819 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase018_verified hl hr p src prof mono hzero).trans
    (show (((2137609 / 2162160) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase018, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase019 : SixPhaseCertificate 23 41 8 1 where
  rows := ![.basic (.mono 0 1), .basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.mono 22 23), .basic (.endpointLow 40 0 13), .reduced 39 1 1 (by decide) 20 ![⟨(401 / 540), (8831 / 11880), 5, 8, 0, true⟩, ⟨(8831 / 11880), (58 / 77), 6, 7, 0, true⟩, ⟨(58 / 77), (6829 / 8910), 7, 6, 0, true⟩, ⟨(6829 / 8910), (5828 / 7425), 8, 5, 0, true⟩, ⟨(5828 / 7425), (178 / 225), 9, 4, 0, true⟩, ⟨(178 / 225), (5917 / 7425), 2, 10, 0, true⟩, ⟨(5917 / 7425), (4 / 5), 9, 4, 0, true⟩, ⟨(4 / 5), (3611 / 4455), 3, 9, 0, true⟩, ⟨(3611 / 4455), (73 / 90), 9, 4, 0, true⟩, ⟨(73 / 90), (33 / 40), 4, 8, 0, true⟩, ⟨(401 / 540), (8831 / 11880), 5, 8, 1, true⟩, ⟨(8831 / 11880), (58 / 77), 6, 7, 1, true⟩, ⟨(58 / 77), (6829 / 8910), 7, 6, 1, true⟩, ⟨(6829 / 8910), (5828 / 7425), 8, 5, 1, true⟩, ⟨(5828 / 7425), (178 / 225), 9, 4, 1, true⟩, ⟨(178 / 225), (5917 / 7425), 2, 10, 1, true⟩, ⟨(5917 / 7425), (4 / 5), 9, 4, 1, true⟩, ⟨(4 / 5), (3611 / 4455), 3, 9, 1, true⟩, ⟨(3611 / 4455), (73 / 90), 9, 4, 1, true⟩, ⟨(73 / 90), (33 / 40), 4, 8, 1, true⟩], .basic (.phase 0 1 5 (by decide)), .reduced 9 1 4 (by decide) 2 ![⟨(7061 / 2160), (4916 / 1485), 4, 2, 0, true⟩, ⟨(7061 / 2160), (4916 / 1485), 4, 2, 1, true⟩], .reduced 10 1 4 (by decide) 4 ![⟨(68791 / 21600), (146 / 45), 9, 1, 0, true⟩, ⟨(146 / 45), (353 / 108), 4, 2, 0, true⟩, ⟨(68791 / 21600), (146 / 45), 9, 1, 1, true⟩, ⟨(146 / 45), (353 / 108), 4, 2, 1, true⟩], .reduced 22 1 3 (by decide) 4 ![⟨(46963 / 21600), (9832 / 4455), 4, 3, 0, true⟩, ⟨(9832 / 4455), (1219 / 540), 7, 2, 0, true⟩, ⟨(46963 / 21600), (9832 / 4455), 4, 3, 1, true⟩, ⟨(9832 / 4455), (1219 / 540), 7, 2, 1, true⟩], .reduced 3 3 5 (by decide) 4 ![⟨(4327 / 1200), (3611 / 990), 3, 2, 0, true⟩, ⟨(3611 / 990), (463 / 120), 8, 1, 0, true⟩, ⟨(4327 / 1200), (3611 / 990), 3, 2, 1, true⟩, ⟨(3611 / 990), (463 / 120), 8, 1, 1, true⟩], .basic (.window [0, 14, 14]), .basic (.window [1, 14, 31, 31]), .basic (.window [20, 31, 31, 31, 31, 31])]
  weight := ![(6 / 7), 1, 1, 1, (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), (6 / 7), 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, (6 / 7), (1 / 7), (1 / 7)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1819 / 2700)
  high := (91 / 135)

theorem sixPhase019_verified : sixPhase019.Verified ((305447 / 308880) : ℚ) := by
  decide +kernel

theorem sixPhase019_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1819 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((91 / 135) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase019_verified hl hr p src prof mono hzero).trans
    (show (((305447 / 308880) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase019, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
