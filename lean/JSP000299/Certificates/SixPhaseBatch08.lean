import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase040 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(3563 / 4950), (1508 / 2079), 2, 11, 0, false⟩, ⟨(1508 / 2079), (3448 / 4725), 3, 10, 0, false⟩, ⟨(3448 / 4725), (2084 / 2835), 4, 9, 0, false⟩, ⟨(2084 / 2835), (701 / 945), 5, 8, 0, false⟩, ⟨(701 / 945), (4964 / 6615), 6, 7, 0, false⟩, ⟨(4964 / 6615), (16 / 21), 7, 6, 0, false⟩, ⟨(16 / 21), (3676 / 4725), 8, 5, 0, false⟩, ⟨(3676 / 4725), (1889 / 2400), 9, 4, 0, false⟩, ⟨(3563 / 4950), (1508 / 2079), 2, 11, 1, false⟩, ⟨(1508 / 2079), (3448 / 4725), 3, 10, 1, false⟩, ⟨(3448 / 4725), (2084 / 2835), 4, 9, 1, false⟩, ⟨(2084 / 2835), (701 / 945), 5, 8, 1, false⟩, ⟨(701 / 945), (4964 / 6615), 6, 7, 1, false⟩, ⟨(4964 / 6615), (16 / 21), 7, 6, 1, false⟩, ⟨(16 / 21), (3676 / 4725), 8, 5, 1, false⟩, ⟨(3676 / 4725), (1889 / 2400), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(394 / 135), (2804 / 945), 5, 2, 0, false⟩, ⟨(2804 / 945), (64867 / 21600), 9, 1, 0, false⟩, ⟨(394 / 135), (2804 / 945), 5, 2, 1, false⟩, ⟨(2804 / 945), (64867 / 21600), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(116 / 45), (2482 / 945), 6, 2, 0, false⟩, ⟨(3563 / 1350), (1508 / 567), 2, 3, 0, false⟩, ⟨(116 / 45), (2482 / 945), 6, 2, 1, false⟩, ⟨(3563 / 1350), (1508 / 567), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(673 / 270), (379 / 150), 10, 1, 0, false⟩, ⟨(763 / 300), (9277 / 3600), 6, 2, 0, false⟩, ⟨(673 / 270), (379 / 150), 10, 1, 1, false⟩, ⟨(763 / 300), (9277 / 3600), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(397 / 270), (1402 / 945), 5, 4, 0, false⟩, ⟨(1402 / 945), (32 / 21), 7, 3, 0, false⟩, ⟨(32 / 21), (373 / 240), 9, 2, 0, false⟩, ⟨(397 / 270), (1402 / 945), 5, 4, 1, false⟩, ⟨(1402 / 945), (32 / 21), 7, 3, 1, false⟩, ⟨(32 / 21), (373 / 240), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(199 / 54), (3676 / 945), 8, 1, 0, false⟩, ⟨(3563 / 900), (754 / 189), 2, 2, 0, false⟩, ⟨(199 / 54), (3676 / 945), 8, 1, 1, false⟩, ⟨(3563 / 900), (754 / 189), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(199 / 54), (9253 / 2400), 8, 1, 0, false⟩, ⟨(199 / 54), (9253 / 2400), 8, 1, 1, false⟩], .basic (.window [5, 9, 14]), .basic (.window [5, 9, 31, 31]), .basic (.window [0, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (7 / 13), (9 / 26), 1, (6 / 13), (1 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (6 / 13), (1 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (92 / 135)
  high := (1841 / 2700)

theorem sixPhase040_verified : sixPhase040.Verified ((61640323 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase040_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((92 / 135) : ℚ) : ℝ)≤A) (hr : A≤(((1841 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase040_verified hl hr p src prof mono hzero).trans
    (show (((61640323 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase040, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase041 : SixPhaseCertificate 22 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 21 22), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(4157 / 5775), (431 / 594), 2, 11, 0, false⟩, ⟨(431 / 594), (19709 / 27000), 3, 10, 0, false⟩, ⟨(19709 / 27000), (1489 / 2025), 4, 9, 0, false⟩, ⟨(1489 / 2025), (16027 / 21600), 5, 8, 0, false⟩, ⟨(16027 / 21600), (7093 / 9450), 6, 7, 0, false⟩, ⟨(7093 / 9450), (823 / 1080), 7, 6, 0, false⟩, ⟨(823 / 1080), (2626 / 3375), 8, 5, 0, false⟩, ⟨(2626 / 3375), (2827 / 3600), 9, 4, 0, false⟩, ⟨(4157 / 5775), (431 / 594), 2, 11, 1, false⟩, ⟨(431 / 594), (19709 / 27000), 3, 10, 1, false⟩, ⟨(19709 / 27000), (1489 / 2025), 4, 9, 1, false⟩, ⟨(1489 / 2025), (16027 / 21600), 5, 8, 1, false⟩, ⟨(16027 / 21600), (7093 / 9450), 6, 7, 1, false⟩, ⟨(7093 / 9450), (823 / 1080), 7, 6, 1, false⟩, ⟨(823 / 1080), (2626 / 3375), 8, 5, 1, false⟩, ⟨(2626 / 3375), (2827 / 3600), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(31513 / 10800), (16027 / 5400), 5, 2, 0, false⟩, ⟨(16027 / 5400), (1201 / 400), 9, 1, 0, false⟩, ⟨(31513 / 10800), (16027 / 5400), 5, 2, 1, false⟩, ⟨(16027 / 5400), (1201 / 400), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9277 / 3600), (7093 / 2700), 6, 2, 0, false⟩, ⟨(4157 / 1575), (431 / 162), 2, 3, 0, false⟩, ⟨(9277 / 3600), (7093 / 2700), 6, 2, 1, false⟩, ⟨(4157 / 1575), (431 / 162), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(53821 / 21600), (3979 / 1575), 10, 1, 0, false⟩, ⟨(2671 / 1050), (4637 / 1800), 6, 2, 0, false⟩, ⟨(53821 / 21600), (3979 / 1575), 10, 1, 1, false⟩, ⟨(2671 / 1050), (4637 / 1800), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(31729 / 21600), (16027 / 10800), 5, 4, 0, false⟩, ⟨(16027 / 10800), (823 / 540), 7, 3, 0, false⟩, ⟨(823 / 540), (559 / 360), 9, 2, 0, false⟩, ⟨(31729 / 21600), (16027 / 10800), 5, 4, 1, false⟩, ⟨(16027 / 10800), (823 / 540), 7, 3, 1, false⟩, ⟨(823 / 540), (559 / 360), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(15919 / 4320), (2626 / 675), 8, 1, 0, false⟩, ⟨(4157 / 1050), (431 / 108), 2, 2, 0, false⟩, ⟨(15919 / 4320), (2626 / 675), 8, 1, 1, false⟩, ⟨(4157 / 1050), (431 / 108), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15919 / 4320), (13879 / 3600), 8, 1, 0, false⟩, ⟨(15919 / 4320), (13879 / 3600), 8, 1, 1, false⟩], .basic (.window [5, 9, 14]), .basic (.window [5, 9, 31, 31]), .basic (.window [0, 31, 31, 31, 31]), .basic (.sublevel [21, 31] 3), .basic (.window [1, 22, 22, 31])]
  weight := ![(6 / 13), (6 / 13), (7 / 13), (7 / 13), (7 / 13), (1 / 13), (9 / 26), 1, (6 / 13), (1 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (6 / 13), (1 / 13), (1 / 13), (1 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1841 / 2700)
  high := (307 / 450)

theorem sixPhase041_verified : sixPhase041.Verified ((12281359 / 12972960) : ℚ) := by
  decide +kernel

theorem sixPhase041_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1841 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((307 / 450) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase041_verified hl hr p src prof mono hzero).trans
    (show (((12281359 / 12972960) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase041, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase042 : SixPhaseCertificate 30 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(24943 / 34650), (503 / 693), 2, 11, 0, false⟩, ⟨(503 / 693), (7667 / 10500), 3, 10, 0, false⟩, ⟨(7667 / 10500), (10426 / 14175), 4, 9, 0, false⟩, ⟨(10426 / 14175), (18703 / 25200), 5, 8, 0, false⟩, ⟨(18703 / 25200), (2759 / 3675), 6, 7, 0, false⟩, ⟨(2759 / 3675), (2881 / 3780), 7, 6, 0, false⟩, ⟨(2881 / 3780), (6128 / 7875), 8, 5, 0, false⟩, ⟨(6128 / 7875), (5641 / 7200), 9, 4, 0, false⟩, ⟨(24943 / 34650), (503 / 693), 2, 11, 1, false⟩, ⟨(503 / 693), (7667 / 10500), 3, 10, 1, false⟩, ⟨(7667 / 10500), (10426 / 14175), 4, 9, 1, false⟩, ⟨(10426 / 14175), (18703 / 25200), 5, 8, 1, false⟩, ⟨(18703 / 25200), (2759 / 3675), 6, 7, 1, false⟩, ⟨(2759 / 3675), (2881 / 3780), 7, 6, 1, false⟩, ⟨(2881 / 3780), (6128 / 7875), 8, 5, 1, false⟩, ⟨(6128 / 7875), (5641 / 7200), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(5251 / 1800), (18703 / 6300), 5, 2, 0, false⟩, ⟨(18703 / 6300), (64841 / 21600), 9, 1, 0, false⟩, ⟨(5251 / 1800), (18703 / 6300), 5, 2, 1, false⟩, ⟨(18703 / 6300), (64841 / 21600), 9, 1, 1, false⟩], .reduced 22 1 3 (by decide) 4 ![⟨(10243 / 4725), (10426 / 4725), 4, 3, 0, false⟩, ⟨(10426 / 4725), (24127 / 10800), 7, 2, 0, false⟩, ⟨(10243 / 4725), (10426 / 4725), 4, 3, 1, false⟩, ⟨(10426 / 4725), (24127 / 10800), 7, 2, 1, false⟩], .reduced 23 1 3 (by decide) 0 ![], .reduced 24 1 2 (by decide) 2 ![⟨(24943 / 12600), (503 / 252), 2, 4, 0, false⟩, ⟨(24943 / 12600), (503 / 252), 2, 4, 1, false⟩], .reduced 25 1 2 (by decide) 4 ![⟨(3409 / 1800), (7303 / 3780), 8, 2, 0, false⟩, ⟨(7303 / 3780), (1709 / 864), 5, 3, 0, false⟩, ⟨(3409 / 1800), (7303 / 3780), 8, 2, 1, false⟩, ⟨(7303 / 3780), (1709 / 864), 5, 3, 1, false⟩], .reduced 26 1 2 (by decide) 6 ![⟨(6511 / 3600), (7667 / 4200), 3, 4, 0, false⟩, ⟨(7667 / 4200), (2893 / 1575), 11, 1, 0, false⟩, ⟨(2893 / 1575), (20441 / 10800), 8, 2, 0, false⟩, ⟨(6511 / 3600), (7667 / 4200), 3, 4, 1, false⟩, ⟨(7667 / 4200), (2893 / 1575), 11, 1, 1, false⟩, ⟨(2893 / 1575), (20441 / 10800), 8, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(587 / 400), (18703 / 12600), 5, 4, 0, false⟩, ⟨(18703 / 12600), (2881 / 1890), 7, 3, 0, false⟩, ⟨(2881 / 1890), (1117 / 720), 9, 2, 0, false⟩, ⟨(587 / 400), (18703 / 12600), 5, 4, 1, false⟩, ⟨(18703 / 12600), (2881 / 1890), 7, 3, 1, false⟩, ⟨(2881 / 1890), (1117 / 720), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(2653 / 720), (6128 / 1575), 8, 1, 0, false⟩, ⟨(24943 / 6300), (503 / 126), 2, 2, 0, false⟩, ⟨(2653 / 720), (6128 / 1575), 8, 1, 1, false⟩, ⟨(24943 / 6300), (503 / 126), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(2653 / 720), (27757 / 7200), 8, 1, 0, false⟩, ⟨(2653 / 720), (27757 / 7200), 8, 1, 1, false⟩], .basic (.window [0, 1]), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31])]
  weight := ![1, 1, (1 / 3), (1 / 3), (4 / 3), (4 / 3), (4 / 3), (1 / 3), (1 / 3), (1 / 3), 1, 1, 1, (7 / 16), 1, (7 / 24), (1 / 24), (5 / 3), (2 / 3), (2 / 3), (2 / 3), 1, 1, 1, (107 / 48), (2 / 3), 1, (1 / 24), (2 / 3), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (307 / 450)
  high := (1843 / 2700)

theorem sixPhase042_verified : sixPhase042.Verified ((497293 / 498960) : ℚ) := by
  decide +kernel

theorem sixPhase042_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((307 / 450) : ℚ) : ℝ)≤A) (hr : A≤(((1843 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase042_verified hl hr p src prof mono hzero).trans
    (show (((497293 / 498960) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase042, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase043 : SixPhaseCertificate 30 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 7 8), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(12472 / 17325), (3019 / 4158), 2, 11, 0, false⟩, ⟨(3019 / 4158), (138049 / 189000), 3, 10, 0, false⟩, ⟨(138049 / 189000), (10429 / 14175), 4, 9, 0, false⟩, ⟨(10429 / 14175), (112247 / 151200), 5, 8, 0, false⟩, ⟨(112247 / 151200), (49673 / 66150), 6, 7, 0, false⟩, ⟨(49673 / 66150), (1921 / 2520), 7, 6, 0, false⟩, ⟨(1921 / 2520), (18386 / 23625), 8, 5, 0, false⟩, ⟨(18386 / 23625), (469 / 600), 9, 4, 0, false⟩, ⟨(12472 / 17325), (3019 / 4158), 2, 11, 1, false⟩, ⟨(3019 / 4158), (138049 / 189000), 3, 10, 1, false⟩, ⟨(138049 / 189000), (10429 / 14175), 4, 9, 1, false⟩, ⟨(10429 / 14175), (112247 / 151200), 5, 8, 1, false⟩, ⟨(112247 / 151200), (49673 / 66150), 6, 7, 1, false⟩, ⟨(49673 / 66150), (1921 / 2520), 7, 6, 1, false⟩, ⟨(1921 / 2520), (18386 / 23625), 8, 5, 1, false⟩, ⟨(18386 / 23625), (469 / 600), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .basic (.phase 7 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(31499 / 10800), (112247 / 37800), 5, 2, 0, false⟩, ⟨(112247 / 37800), (16207 / 5400), 9, 1, 0, false⟩, ⟨(31499 / 10800), (112247 / 37800), 5, 2, 1, false⟩, ⟨(112247 / 37800), (16207 / 5400), 9, 1, 1, false⟩], .reduced 22 1 3 (by decide) 4 ![⟨(10244 / 4725), (10429 / 4725), 4, 3, 0, false⟩, ⟨(10429 / 4725), (6029 / 2700), 7, 2, 0, false⟩, ⟨(10244 / 4725), (10429 / 4725), 4, 3, 1, false⟩, ⟨(10429 / 4725), (6029 / 2700), 7, 2, 1, false⟩], .reduced 24 1 2 (by decide) 4 ![⟨(1709 / 864), (112247 / 56700), 5, 3, 0, false⟩, ⟨(3118 / 1575), (3019 / 1512), 2, 4, 0, false⟩, ⟨(1709 / 864), (112247 / 56700), 5, 3, 1, false⟩, ⟨(3118 / 1575), (3019 / 1512), 2, 4, 1, false⟩], .reduced 25 1 2 (by decide) 4 ![⟨(20441 / 10800), (1826 / 945), 8, 2, 0, false⟩, ⟨(1826 / 945), (427 / 216), 5, 3, 0, false⟩, ⟨(20441 / 10800), (1826 / 945), 8, 2, 1, false⟩, ⟨(1826 / 945), (427 / 216), 5, 3, 1, false⟩], .reduced 26 1 2 (by decide) 6 ![⟨(13013 / 7200), (138049 / 75600), 3, 4, 0, false⟩, ⟨(138049 / 75600), (2894 / 1575), 11, 1, 0, false⟩, ⟨(2894 / 1575), (5107 / 2700), 8, 2, 0, false⟩, ⟨(13013 / 7200), (138049 / 75600), 3, 4, 1, false⟩, ⟨(138049 / 75600), (2894 / 1575), 11, 1, 1, false⟩, ⟨(2894 / 1575), (5107 / 2700), 8, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(31667 / 21600), (112247 / 75600), 5, 4, 0, false⟩, ⟨(112247 / 75600), (1921 / 1260), 7, 3, 0, false⟩, ⟨(1921 / 1260), (31 / 20), 9, 2, 0, false⟩, ⟨(31667 / 21600), (112247 / 75600), 5, 4, 1, false⟩, ⟨(112247 / 75600), (1921 / 1260), 7, 3, 1, false⟩, ⟨(1921 / 1260), (31 / 20), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(15917 / 4320), (18386 / 4725), 8, 1, 0, false⟩, ⟨(6236 / 1575), (3019 / 756), 2, 2, 0, false⟩, ⟨(15917 / 4320), (18386 / 4725), 8, 1, 1, false⟩, ⟨(6236 / 1575), (3019 / 756), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15917 / 4320), (771 / 200), 8, 1, 0, false⟩, ⟨(15917 / 4320), (771 / 200), 8, 1, 1, false⟩], .basic (.window [1, 1]), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31])]
  weight := ![1, 1, (2 / 3), (1 / 3), (1 / 3), (4 / 3), (4 / 3), (4 / 3), (1 / 3), 1, (1 / 3), 1, 1, 1, (7 / 16), 1, (1 / 3), (2 / 3), (5 / 3), (2 / 3), (2 / 3), 1, 1, 1, (107 / 48), (2 / 3), 1, (1 / 24), (2 / 3), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1843 / 2700)
  high := (461 / 675)

theorem sixPhase043_verified : sixPhase043.Verified ((7419637 / 7484400) : ℚ) := by
  decide +kernel

theorem sixPhase043_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1843 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((461 / 675) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase043_verified hl hr p src prof mono hzero).trans
    (show (((7419637 / 7484400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase043, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase044 : SixPhaseCertificate 29 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 4 5), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 14 15), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 21 22), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(1663 / 2310), (1510 / 2079), 2, 11, 0, false⟩, ⟨(1510 / 2079), (34523 / 47250), 3, 10, 0, false⟩, ⟨(34523 / 47250), (10432 / 14175), 4, 9, 0, false⟩, ⟨(10432 / 14175), (28069 / 37800), 5, 8, 0, false⟩, ⟨(28069 / 37800), (24842 / 33075), 6, 7, 0, false⟩, ⟨(24842 / 33075), (1441 / 1890), 7, 6, 0, false⟩, ⟨(1441 / 1890), (18388 / 23625), 8, 5, 0, false⟩, ⟨(18388 / 23625), (1123 / 1440), 9, 4, 0, false⟩, ⟨(1663 / 2310), (1510 / 2079), 2, 11, 1, false⟩, ⟨(1510 / 2079), (34523 / 47250), 3, 10, 1, false⟩, ⟨(34523 / 47250), (10432 / 14175), 4, 9, 1, false⟩, ⟨(10432 / 14175), (28069 / 37800), 5, 8, 1, false⟩, ⟨(28069 / 37800), (24842 / 33075), 6, 7, 1, false⟩, ⟨(24842 / 33075), (1441 / 1890), 7, 6, 1, false⟩, ⟨(1441 / 1890), (18388 / 23625), 8, 5, 1, false⟩, ⟨(18388 / 23625), (1123 / 1440), 9, 4, 1, false⟩], .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(7873 / 2700), (28069 / 9450), 5, 2, 0, false⟩, ⟨(28069 / 9450), (4321 / 1440), 9, 1, 0, false⟩, ⟨(7873 / 2700), (28069 / 9450), 5, 2, 1, false⟩, ⟨(28069 / 9450), (4321 / 1440), 9, 1, 1, false⟩], .reduced 22 1 3 (by decide) 4 ![⟨(683 / 315), (10432 / 4725), 4, 3, 0, false⟩, ⟨(10432 / 4725), (1607 / 720), 7, 2, 0, false⟩, ⟨(683 / 315), (10432 / 4725), 4, 3, 1, false⟩, ⟨(10432 / 4725), (1607 / 720), 7, 2, 1, false⟩], .reduced 23 1 3 (by decide) 0 ![], .reduced 24 1 2 (by decide) 4 ![⟨(427 / 216), (1663 / 840), 5, 3, 0, false⟩, ⟨(1663 / 840), (755 / 378), 2, 4, 0, false⟩, ⟨(427 / 216), (1663 / 840), 5, 3, 1, false⟩, ⟨(1663 / 840), (755 / 378), 2, 4, 1, false⟩], .reduced 25 1 2 (by decide) 4 ![⟨(5107 / 2700), (487 / 252), 8, 2, 0, false⟩, ⟨(487 / 252), (569 / 288), 5, 3, 0, false⟩, ⟨(5107 / 2700), (487 / 252), 8, 2, 1, false⟩, ⟨(487 / 252), (569 / 288), 5, 3, 1, false⟩], .reduced 26 1 2 (by decide) 6 ![⟨(3251 / 1800), (34523 / 18900), 3, 4, 0, false⟩, ⟨(34523 / 18900), (193 / 105), 11, 1, 0, false⟩, ⟨(193 / 105), (1361 / 720), 8, 2, 0, false⟩, ⟨(3251 / 1800), (34523 / 18900), 3, 4, 1, false⟩, ⟨(34523 / 18900), (193 / 105), 11, 1, 1, false⟩, ⟨(193 / 105), (1361 / 720), 8, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(7909 / 5400), (28069 / 18900), 5, 4, 0, false⟩, ⟨(28069 / 18900), (1441 / 945), 7, 3, 0, false⟩, ⟨(1441 / 945), (223 / 144), 9, 2, 0, false⟩, ⟨(7909 / 5400), (28069 / 18900), 5, 4, 1, false⟩, ⟨(28069 / 18900), (1441 / 945), 7, 3, 1, false⟩, ⟨(1441 / 945), (223 / 144), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(3979 / 1080), (18388 / 4725), 8, 1, 0, false⟩, ⟨(1663 / 420), (755 / 189), 2, 2, 0, false⟩, ⟨(3979 / 1080), (18388 / 4725), 8, 1, 1, false⟩, ⟨(1663 / 420), (755 / 189), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(3979 / 1080), (5551 / 1440), 8, 1, 0, false⟩, ⟨(3979 / 1080), (5551 / 1440), 8, 1, 1, false⟩], .basic (.window [0, 0]), .basic (.window [5, 9, 14]), .basic (.window [0, 31, 31, 31, 31])]
  weight := ![1, 1, (1 / 3), (1 / 3), (4 / 3), (4 / 3), (4 / 3), (1 / 3), (1 / 3), (1 / 3), 1, 1, 1, (7 / 16), 1, (1 / 3), (5 / 3), (2 / 3), (2 / 3), (2 / 3), 1, 1, 1, (107 / 48), (2 / 3), 1, (1 / 24), (2 / 3), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (461 / 675)
  high := (41 / 60)

theorem sixPhase044_verified : sixPhase044.Verified ((273403 / 277200) : ℚ) := by
  decide +kernel

theorem sixPhase044_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((461 / 675) : ℚ) : ℝ)≤A) (hr : A≤(((41 / 60) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase044_verified hl hr p src prof mono hzero).trans
    (show (((273403 / 277200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase044, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
