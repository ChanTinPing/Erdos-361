import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase070 : SixPhaseCertificate 33 42 8 2 where
  rows := ![.basic (.mono 0 1), .basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(3371 / 3960), (30097 / 34650), 6, 6, 0, false⟩, ⟨(30097 / 34650), (5528 / 6237), 2, 9, 0, false⟩, ⟨(5528 / 6237), (36391 / 40425), 8, 4, 0, false⟩, ⟨(36391 / 40425), (37001 / 39600), 4, 7, 0, false⟩, ⟨(3371 / 3960), (20689 / 24255), 5, 7, 1, false⟩, ⟨(20689 / 24255), (3062 / 3465), 6, 6, 1, false⟩, ⟨(3062 / 3465), (64219 / 69300), 7, 5, 1, false⟩, ⟨(64219 / 69300), (37001 / 39600), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(76 / 99), (30097 / 38500), 8, 5, 0, false⟩, ⟨(30097 / 38500), (2764 / 3465), 2, 10, 0, false⟩, ⟨(2764 / 3465), (11503 / 13860), 4, 8, 0, false⟩, ⟨(11503 / 13860), (67381 / 79200), 6, 6, 0, false⟩, ⟨(30097 / 38500), (2764 / 3465), 2, 10, 1, false⟩, ⟨(2764 / 3465), (8441 / 10395), 3, 9, 1, false⟩, ⟨(8441 / 10395), (11503 / 13860), 4, 8, 1, false⟩, ⟨(11503 / 13860), (67381 / 79200), 5, 7, 1, false⟩], .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(13291 / 3300), (37 / 9), 7, 1, 1, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(1297 / 396), (11503 / 3465), 4, 2, 0, false⟩, ⟨(11503 / 3465), (266011 / 79200), 8, 1, 0, false⟩, ⟨(1297 / 396), (11503 / 3465), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(383 / 120), (25939 / 7920), 4, 2, 0, false⟩, ⟨(383 / 120), (25939 / 7920), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(36391 / 11550), (22979 / 7200), 4, 2, 0, false⟩, ⟨(3077 / 990), (36391 / 11550), 9, 1, 1, false⟩, ⟨(36391 / 11550), (22979 / 7200), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(5161 / 1980), (5528 / 2079), 2, 3, 0, false⟩, ⟨(5161 / 1980), (3062 / 1155), 6, 2, 1, false⟩, ⟨(3062 / 1155), (213043 / 79200), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(161 / 66), (199801 / 79200), 6, 2, 0, false⟩, ⟨(161 / 66), (199801 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(9329 / 3960), (55273 / 23100), 10, 1, 0, false⟩, ⟨(55273 / 23100), (9659 / 3960), 6, 2, 0, false⟩, ⟨(9329 / 3960), (8441 / 3465), 3, 3, 1, false⟩, ⟨(8441 / 3465), (9659 / 3960), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(409 / 180), (186559 / 79200), 10, 1, 0, false⟩, ⟨(163073 / 69300), (186559 / 79200), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(1279 / 660), (30097 / 15400), 8, 2, 0, false⟩, ⟨(30097 / 15400), (1382 / 693), 2, 4, 0, false⟩, ⟨(1382 / 693), (6403 / 3168), 10, 1, 0, false⟩, ⟨(1279 / 660), (30097 / 15400), 5, 3, 1, false⟩, ⟨(30097 / 15400), (1382 / 693), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(635 / 396), (11503 / 6930), 4, 4, 0, false⟩, ⟨(11503 / 6930), (133591 / 79200), 6, 3, 0, false⟩, ⟨(635 / 396), (11503 / 6930), 4, 4, 1, false⟩, ⟨(11503 / 6930), (133591 / 79200), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(13301 / 3960), (74779 / 19800), 8, 1, 0, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(13301 / 3960), (142937 / 39600), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [9, 9, 30, 30])]
  weight := ![1, (1 / 2), (1 / 2), (3 / 2), (3 / 2), (3 / 2), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 2, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (331 / 495)
  high := (2207 / 3300)

theorem sixPhase070_verified : sixPhase070.Verified ((31988339 / 33264000) : ℚ) := by
  exact (show sixPhase070.FastVerified ((31988339 / 33264000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase070_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((331 / 495) : ℚ) : ℝ)≤A) (hr : A≤(((2207 / 3300) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase070_verified hl hr p src prof mono hzero).trans
    (show (((31988339 / 33264000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase070, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase071 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(67381 / 79200), (1759 / 2025), 6, 6, 0, false⟩, ⟨(1759 / 2025), (55283 / 62370), 2, 9, 0, false⟩, ⟨(55283 / 62370), (1418 / 1575), 8, 4, 0, false⟩, ⟨(1418 / 1575), (1681 / 1800), 4, 7, 0, false⟩, ⟨(67381 / 79200), (413789 / 485100), 5, 7, 1, false⟩, ⟨(413789 / 485100), (183721 / 207900), 6, 6, 1, false⟩, ⟨(183721 / 207900), (139 / 150), 7, 5, 1, false⟩, ⟨(139 / 150), (1681 / 1800), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(1519 / 1980), (1759 / 2250), 8, 5, 0, false⟩, ⟨(1759 / 2250), (55283 / 69300), 2, 10, 0, false⟩, ⟨(55283 / 69300), (57517 / 69300), 4, 8, 0, false⟩, ⟨(57517 / 69300), (3061 / 3600), 6, 6, 0, false⟩, ⟨(1759 / 2250), (55283 / 69300), 2, 10, 1, false⟩, ⟨(55283 / 69300), (506483 / 623700), 3, 9, 1, false⟩, ⟨(506483 / 623700), (57517 / 69300), 4, 8, 1, false⟩, ⟨(57517 / 69300), (3061 / 3600), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(266011 / 79200), (1549 / 450), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(25939 / 7920), (57517 / 17325), 4, 2, 0, false⟩, ⟨(57517 / 17325), (12091 / 3600), 8, 1, 0, false⟩, ⟨(25939 / 7920), (57517 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22979 / 7200), (131 / 40), 4, 2, 0, false⟩, ⟨(22979 / 7200), (131 / 40), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(709 / 225), (11489 / 3600), 4, 2, 0, false⟩, ⟨(61537 / 19800), (709 / 225), 9, 1, 1, false⟩, ⟨(709 / 225), (11489 / 3600), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(103211 / 39600), (55283 / 20790), 2, 3, 0, false⟩, ⟨(103211 / 39600), (183721 / 69300), 6, 2, 1, false⟩, ⟨(183721 / 69300), (9683 / 3600), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9659 / 3960), (1009 / 400), 6, 2, 0, false⟩, ⟨(9659 / 3960), (1009 / 400), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186559 / 79200), (359 / 150), 10, 1, 0, false⟩, ⟨(359 / 150), (439 / 180), 6, 2, 0, false⟩, ⟨(186559 / 79200), (506483 / 207900), 3, 3, 1, false⟩, ⟨(506483 / 207900), (439 / 180), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(8179 / 3600), (8479 / 3600), 10, 1, 0, false⟩, ⟨(353 / 150), (8479 / 3600), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(76727 / 39600), (1759 / 900), 8, 2, 0, false⟩, ⟨(1759 / 900), (55283 / 27720), 2, 4, 0, false⟩, ⟨(55283 / 27720), (97 / 48), 10, 1, 0, false⟩, ⟨(76727 / 39600), (1759 / 900), 5, 3, 1, false⟩, ⟨(1759 / 900), (55283 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12697 / 7920), (57517 / 34650), 4, 4, 0, false⟩, ⟨(57517 / 34650), (6071 / 3600), 6, 3, 0, false⟩, ⟨(12697 / 7920), (57517 / 34650), 4, 4, 1, false⟩, ⟨(57517 / 34650), (6071 / 3600), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(266011 / 79200), (1133 / 300), 8, 1, 0, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(266011 / 79200), (6497 / 1800), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [9, 9, 30, 30])]
  weight := ![(1 / 2), (1 / 2), (3 / 2), (3 / 2), (3 / 2), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 2, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2207 / 3300)
  high := (301 / 450)

theorem sixPhase071_verified : sixPhase071.Verified ((31937753 / 33264000) : ℚ) := by
  exact (show sixPhase071.FastVerified ((31937753 / 33264000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase071_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2207 / 3300) : ℚ) : ℝ)≤A) (hr : A≤(((301 / 450) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase071_verified hl hr p src prof mono hzero).trans
    (show (((31937753 / 33264000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase071, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase072 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(3061 / 3600), (270899 / 311850), 6, 6, 0, false⟩, ⟨(270899 / 311850), (359 / 405), 2, 9, 0, false⟩, ⟨(359 / 405), (109199 / 121275), 8, 4, 0, false⟩, ⟨(109199 / 121275), (4107 / 4400), 4, 7, 0, false⟩, ⟨(3061 / 3600), (2687 / 3150), 5, 7, 1, false⟩, ⟨(2687 / 3150), (1193 / 1350), 6, 6, 1, false⟩, ⟨(1193 / 1350), (64217 / 69300), 7, 5, 1, false⟩, ⟨(64217 / 69300), (4107 / 4400), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(23 / 30), (270899 / 346500), 8, 5, 0, false⟩, ⟨(270899 / 346500), (359 / 450), 2, 10, 0, false⟩, ⟨(359 / 450), (83 / 100), 4, 8, 0, false⟩, ⟨(83 / 100), (67303 / 79200), 6, 6, 0, false⟩, ⟨(270899 / 346500), (359 / 450), 2, 10, 1, false⟩, ⟨(359 / 450), (3289 / 4050), 3, 9, 1, false⟩, ⟨(3289 / 4050), (83 / 100), 4, 8, 1, false⟩, ⟨(83 / 100), (67303 / 79200), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(12091 / 3600), (11359 / 3300), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(131 / 40), (83 / 25), 4, 2, 0, false⟩, ⟨(83 / 25), (265993 / 79200), 8, 1, 0, false⟩, ⟨(131 / 40), (83 / 25), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(11489 / 3600), (25937 / 7920), 4, 2, 0, false⟩, ⟨(11489 / 3600), (25937 / 7920), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(109199 / 34650), (2553 / 800), 4, 2, 0, false⟩, ⟨(2797 / 900), (109199 / 34650), 9, 1, 1, false⟩, ⟨(109199 / 34650), (2553 / 800), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 3 ![⟨(4691 / 1800), (359 / 135), 2, 3, 0, false⟩, ⟨(4691 / 1800), (1193 / 450), 6, 2, 1, false⟩, ⟨(1193 / 450), (71003 / 26400), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(439 / 180), (199763 / 79200), 6, 2, 0, false⟩, ⟨(439 / 180), (199763 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(8479 / 3600), (18433 / 7700), 10, 1, 0, false⟩, ⟨(18433 / 7700), (1073 / 440), 6, 2, 0, false⟩, ⟨(8479 / 3600), (3289 / 1350), 3, 3, 1, false⟩, ⟨(3289 / 1350), (1073 / 440), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(1363 / 600), (186517 / 79200), 10, 1, 0, false⟩, ⟨(163099 / 69300), (186517 / 79200), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(3487 / 1800), (270899 / 138600), 8, 2, 0, false⟩, ⟨(270899 / 138600), (359 / 180), 2, 4, 0, false⟩, ⟨(359 / 180), (6401 / 3168), 10, 1, 0, false⟩, ⟨(3487 / 1800), (270899 / 138600), 5, 3, 1, false⟩, ⟨(270899 / 138600), (359 / 180), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(577 / 360), (83 / 50), 4, 4, 0, false⟩, ⟨(83 / 50), (14837 / 8800), 6, 3, 0, false⟩, ⟨(577 / 360), (83 / 50), 4, 4, 1, false⟩, ⟨(83 / 50), (14837 / 8800), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(12091 / 3600), (74777 / 19800), 8, 1, 0, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(12091 / 3600), (142931 / 39600), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [9, 9, 30, 30])]
  weight := ![(1 / 2), (1 / 2), (3 / 2), (3 / 2), (3 / 2), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 2, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (301 / 450)
  high := (6623 / 9900)

theorem sixPhase072_verified : sixPhase072.Verified ((2898757 / 3024000) : ℚ) := by
  exact (show sixPhase072.FastVerified ((2898757 / 3024000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase072_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((301 / 450) : ℚ) : ℝ)≤A) (hr : A≤(((6623 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase072_verified hl hr p src prof mono hzero).trans
    (show (((2898757 / 3024000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase072, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase073 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(67303 / 79200), (45152 / 51975), 6, 6, 0, false⟩, ⟨(45152 / 51975), (55289 / 62370), 2, 9, 0, false⟩, ⟨(55289 / 62370), (36404 / 40425), 8, 4, 0, false⟩, ⟨(36404 / 40425), (2309 / 2475), 4, 7, 0, false⟩, ⟨(67303 / 79200), (413807 / 485100), 5, 7, 1, false⟩, ⟨(413807 / 485100), (61241 / 69300), 6, 6, 1, false⟩, ⟨(61241 / 69300), (16054 / 17325), 7, 5, 1, false⟩, ⟨(16054 / 17325), (2309 / 2475), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(1517 / 1980), (22576 / 28875), 8, 5, 0, false⟩, ⟨(22576 / 28875), (55289 / 69300), 2, 10, 0, false⟩, ⟨(55289 / 69300), (57521 / 69300), 4, 8, 0, false⟩, ⟨(57521 / 69300), (2102 / 2475), 6, 6, 0, false⟩, ⟨(22576 / 28875), (55289 / 69300), 2, 10, 1, false⟩, ⟨(55289 / 69300), (56281 / 69300), 3, 9, 1, false⟩, ⟨(56281 / 69300), (57521 / 69300), 4, 8, 1, false⟩, ⟨(57521 / 69300), (2102 / 2475), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(265993 / 79200), (8519 / 2475), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(25937 / 7920), (57521 / 17325), 4, 2, 0, false⟩, ⟨(57521 / 17325), (8312 / 2475), 8, 1, 0, false⟩, ⟨(25937 / 7920), (57521 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(2553 / 800), (1621 / 495), 4, 2, 0, false⟩, ⟨(2553 / 800), (1621 / 495), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(18202 / 5775), (718 / 225), 4, 2, 0, false⟩, ⟨(61531 / 19800), (18202 / 5775), 9, 1, 1, false⟩, ⟨(18202 / 5775), (718 / 225), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(103193 / 39600), (45152 / 17325), 6, 2, 0, false⟩, ⟨(45152 / 17325), (55289 / 20790), 2, 3, 0, false⟩, ⟨(103193 / 39600), (61241 / 23100), 6, 2, 1, false⟩, ⟨(61241 / 23100), (6656 / 2475), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(1073 / 440), (6242 / 2475), 6, 2, 0, false⟩, ⟨(1073 / 440), (6242 / 2475), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186517 / 79200), (13828 / 5775), 10, 1, 0, false⟩, ⟨(13828 / 5775), (1207 / 495), 6, 2, 0, false⟩, ⟨(186517 / 79200), (56281 / 23100), 3, 3, 1, false⟩, ⟨(56281 / 23100), (1207 / 495), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(8177 / 3600), (5828 / 2475), 10, 1, 0, false⟩, ⟨(40778 / 17325), (5828 / 2475), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(25567 / 13200), (11288 / 5775), 8, 2, 0, false⟩, ⟨(11288 / 5775), (55289 / 27720), 2, 4, 0, false⟩, ⟨(55289 / 27720), (200 / 99), 10, 1, 0, false⟩, ⟨(25567 / 13200), (11288 / 5775), 5, 3, 1, false⟩, ⟨(11288 / 5775), (55289 / 27720), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12691 / 7920), (57521 / 34650), 4, 4, 0, false⟩, ⟨(57521 / 34650), (4172 / 2475), 6, 3, 0, false⟩, ⟨(12691 / 7920), (57521 / 34650), 4, 4, 1, false⟩, ⟨(57521 / 34650), (4172 / 2475), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(265993 / 79200), (9347 / 2475), 8, 1, 0, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(265993 / 79200), (8933 / 2475), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [9, 9, 30, 30])]
  weight := ![(1 / 2), (1 / 2), (3 / 2), (3 / 2), (3 / 2), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 2, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6623 / 9900)
  high := (184 / 275)

theorem sixPhase073_verified : sixPhase073.Verified ((4547843 / 4752000) : ℚ) := by
  exact (show sixPhase073.FastVerified ((4547843 / 4752000) : ℚ) from by decide +kernel).toVerified

theorem sixPhase073_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6623 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((184 / 275) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase073_verified hl hr p src prof mono hzero).trans
    (show (((4547843 / 4752000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase073, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase074 : SixPhaseCertificate 32 42 8 2 where
  rows := ![.basic (.mono 4 5), .basic (.mono 5 6), .basic (.mono 6 7), .basic (.mono 7 8), .basic (.mono 8 9), .basic (.mono 10 11), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 28 29), .basic (.mono 29 30), .reduced 38 1 1 (by decide) 8 ![⟨(2102 / 2475), (10837 / 12474), 6, 6, 0, false⟩, ⟨(10837 / 12474), (27646 / 31185), 2, 9, 0, false⟩, ⟨(27646 / 31185), (4369 / 4851), 8, 4, 0, false⟩, ⟨(4369 / 4851), (1477 / 1584), 4, 7, 0, false⟩, ⟨(2102 / 2475), (103454 / 121275), 5, 7, 1, false⟩, ⟨(103454 / 121275), (45931 / 51975), 6, 6, 1, false⟩, ⟨(45931 / 51975), (1427 / 1540), 7, 5, 1, false⟩, ⟨(1427 / 1540), (1477 / 1584), 8, 4, 1, false⟩], .reduced 39 1 1 (by decide) 8 ![⟨(379 / 495), (10837 / 13860), 8, 5, 0, false⟩, ⟨(10837 / 13860), (13823 / 17325), 2, 10, 0, false⟩, ⟨(13823 / 17325), (57523 / 69300), 4, 8, 0, false⟩, ⟨(57523 / 69300), (2689 / 3168), 6, 6, 0, false⟩, ⟨(10837 / 13860), (13823 / 17325), 2, 10, 1, false⟩, ⟨(13823 / 17325), (126638 / 155925), 3, 9, 1, false⟩, ⟨(126638 / 155925), (57523 / 69300), 4, 8, 1, false⟩, ⟨(57523 / 69300), (2689 / 3168), 5, 7, 1, false⟩], .basic (.span 41), .reduced 8 1 5 (by decide) 1 ![⟨(8312 / 2475), (1363 / 396), 8, 1, 0, false⟩], .reduced 9 1 4 (by decide) 3 ![⟨(1621 / 495), (57523 / 17325), 4, 2, 0, false⟩, ⟨(57523 / 17325), (10639 / 3168), 8, 1, 0, false⟩, ⟨(1621 / 495), (57523 / 17325), 4, 2, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(718 / 225), (1729 / 528), 4, 2, 0, false⟩, ⟨(718 / 225), (1729 / 528), 4, 2, 1, false⟩], .reduced 11 1 4 (by decide) 3 ![⟨(4369 / 1386), (919 / 288), 4, 2, 0, false⟩, ⟨(7691 / 2475), (4369 / 1386), 9, 1, 1, false⟩, ⟨(4369 / 1386), (919 / 288), 4, 2, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(6449 / 2475), (10837 / 4158), 6, 2, 0, false⟩, ⟨(10837 / 4158), (27646 / 10395), 2, 3, 0, false⟩, ⟨(6449 / 2475), (45931 / 17325), 6, 2, 1, false⟩, ⟨(45931 / 17325), (8519 / 3168), 9, 1, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(1207 / 495), (2663 / 1056), 6, 2, 0, false⟩, ⟨(1207 / 495), (2663 / 1056), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(5828 / 2475), (2213 / 924), 10, 1, 0, false⟩, ⟨(2213 / 924), (1931 / 792), 6, 2, 0, false⟩, ⟨(5828 / 2475), (126638 / 51975), 3, 3, 1, false⟩, ⟨(126638 / 51975), (1931 / 792), 6, 2, 1, false⟩], .reduced 21 1 3 (by decide) 2 ![⟨(511 / 225), (7459 / 3168), 10, 1, 0, false⟩, ⟨(725 / 308), (7459 / 3168), 3, 3, 1, false⟩], .reduced 25 1 2 (by decide) 5 ![⟨(4793 / 2475), (10837 / 5544), 8, 2, 0, false⟩, ⟨(10837 / 5544), (13823 / 6930), 2, 4, 0, false⟩, ⟨(13823 / 6930), (711 / 352), 10, 1, 0, false⟩, ⟨(4793 / 2475), (10837 / 5544), 5, 3, 1, false⟩, ⟨(10837 / 5544), (13823 / 6930), 2, 4, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(793 / 495), (57523 / 34650), 4, 4, 0, false⟩, ⟨(57523 / 34650), (5339 / 3168), 6, 3, 0, false⟩, ⟨(793 / 495), (57523 / 34650), 4, 4, 1, false⟩, ⟨(57523 / 34650), (5339 / 3168), 8, 2, 1, false⟩], .early 40, .reduced 4 5 5 (by decide) 1 ![⟨(8312 / 2475), (997 / 264), 8, 1, 0, false⟩], .reduced 6 3 5 (by decide) 1 ![⟨(8312 / 2475), (5717 / 1584), 8, 1, 0, false⟩], .basic (.window [0, 0, 28]), .basic (.window [9, 9, 30, 30])]
  weight := ![(1 / 2), (1 / 2), (3 / 2), (3 / 2), (3 / 2), 2, 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), 1, 1, (5 / 2), 1, (1 / 2), (5 / 2), (1 / 2), 1, 2, 2, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (184 / 275)
  high := (265 / 396)

theorem sixPhase074_verified : sixPhase074.Verified ((1271339 / 1330560) : ℚ) := by
  exact (show sixPhase074.FastVerified ((1271339 / 1330560) : ℚ) from by decide +kernel).toVerified

theorem sixPhase074_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((184 / 275) : ℚ) : ℝ)≤A) (hr : A≤(((265 / 396) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase074_verified hl hr p src prof mono hzero).trans
    (show (((1271339 / 1330560) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase074, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
