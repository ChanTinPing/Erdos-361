import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase035 : SixPhaseCertificate 19 41 8 1 where
  rows := ![.basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 30 31), .basic (.span 40), .reduced 39 1 1 (by decide) 18 ![⟨(4156 / 5775), (3011 / 4158), 2, 11, 0, false⟩, ⟨(3011 / 4158), (27541 / 37800), 3, 10, 0, false⟩, ⟨(27541 / 37800), (2081 / 2835), 4, 9, 0, false⟩, ⟨(2081 / 2835), (22403 / 30240), 5, 8, 0, false⟩, ⟨(22403 / 30240), (9917 / 13230), 6, 7, 0, false⟩, ⟨(9917 / 13230), (1151 / 1512), 7, 6, 0, false⟩, ⟨(1151 / 1512), (3674 / 4725), 8, 5, 0, false⟩, ⟨(3674 / 4725), (2078 / 2625), 9, 4, 0, false⟩, ⟨(2078 / 2625), (1433 / 1800), 2, 10, 0, false⟩, ⟨(4156 / 5775), (3011 / 4158), 2, 11, 1, false⟩, ⟨(3011 / 4158), (27541 / 37800), 3, 10, 1, false⟩, ⟨(27541 / 37800), (2081 / 2835), 4, 9, 1, false⟩, ⟨(2081 / 2835), (22403 / 30240), 5, 8, 1, false⟩, ⟨(22403 / 30240), (9917 / 13230), 6, 7, 1, false⟩, ⟨(9917 / 13230), (1151 / 1512), 7, 6, 1, false⟩, ⟨(1151 / 1512), (3674 / 4725), 8, 5, 1, false⟩, ⟨(3674 / 4725), (2078 / 2625), 9, 4, 1, false⟩, ⟨(2078 / 2625), (1433 / 1800), 2, 10, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(6311 / 2160), (22403 / 7560), 5, 2, 0, false⟩, ⟨(22403 / 7560), (5411 / 1800), 9, 1, 0, false⟩, ⟨(6311 / 2160), (22403 / 7560), 5, 2, 1, false⟩, ⟨(22403 / 7560), (5411 / 1800), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(1859 / 720), (9917 / 3780), 6, 2, 0, false⟩, ⟨(4156 / 1575), (3011 / 1134), 2, 3, 0, false⟩, ⟨(1859 / 720), (9917 / 3780), 6, 2, 1, false⟩, ⟨(4156 / 1575), (3011 / 1134), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(10787 / 4320), (3982 / 1575), 10, 1, 0, false⟩, ⟨(1334 / 525), (2323 / 900), 6, 2, 0, false⟩, ⟨(10787 / 4320), (3982 / 1575), 10, 1, 1, false⟩, ⟨(1334 / 525), (2323 / 900), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(6383 / 4320), (22403 / 15120), 5, 4, 0, false⟩, ⟨(22403 / 15120), (1151 / 756), 7, 3, 0, false⟩, ⟨(1151 / 756), (281 / 180), 9, 2, 0, false⟩, ⟨(6383 / 4320), (22403 / 15120), 5, 4, 1, false⟩, ⟨(22403 / 15120), (1151 / 756), 7, 3, 1, false⟩, ⟨(1151 / 756), (281 / 180), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(3185 / 864), (3674 / 945), 8, 1, 0, false⟩, ⟨(2078 / 525), (3011 / 756), 2, 2, 0, false⟩, ⟨(3185 / 864), (3674 / 945), 8, 1, 1, false⟩, ⟨(2078 / 525), (3011 / 756), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(3185 / 864), (6941 / 1800), 8, 1, 0, false⟩, ⟨(3185 / 864), (6941 / 1800), 8, 1, 1, false⟩], .basic (.sublevel [31, 31] 13), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 30] 3), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (6 / 13), (7 / 13), (9 / 26), 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (367 / 540)
  high := (17 / 25)

theorem sixPhase035_verified : sixPhase035.Verified ((62807963 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase035_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((367 / 540) : ℚ) : ℝ)≤A) (hr : A≤(((17 / 25) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase035_verified hl hr p src prof mono hzero).trans
    (show (((62807963 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase035, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase036 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 29 30), .basic (.mono 30 31), .basic (.span 40), .reduced 39 1 1 (by decide) 18 ![⟨(2267 / 3150), (502 / 693), 2, 11, 0, false⟩, ⟨(502 / 693), (11479 / 15750), 3, 10, 0, false⟩, ⟨(11479 / 15750), (10408 / 14175), 4, 9, 0, false⟩, ⟨(10408 / 14175), (9337 / 12600), 5, 8, 0, false⟩, ⟨(9337 / 12600), (8266 / 11025), 6, 7, 0, false⟩, ⟨(8266 / 11025), (1439 / 1890), 7, 6, 0, false⟩, ⟨(1439 / 1890), (6124 / 7875), 8, 5, 0, false⟩, ⟨(6124 / 7875), (24937 / 31500), 9, 4, 0, false⟩, ⟨(24937 / 31500), (5719 / 7200), 2, 10, 0, false⟩, ⟨(2267 / 3150), (502 / 693), 2, 11, 1, false⟩, ⟨(502 / 693), (11479 / 15750), 3, 10, 1, false⟩, ⟨(11479 / 15750), (10408 / 14175), 4, 9, 1, false⟩, ⟨(10408 / 14175), (9337 / 12600), 5, 8, 1, false⟩, ⟨(9337 / 12600), (8266 / 11025), 6, 7, 1, false⟩, ⟨(8266 / 11025), (1439 / 1890), 7, 6, 1, false⟩, ⟨(1439 / 1890), (6124 / 7875), 8, 5, 1, false⟩, ⟨(6124 / 7875), (24937 / 31500), 9, 4, 1, false⟩, ⟨(24937 / 31500), (5719 / 7200), 2, 10, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 13 1 4 (by decide) 4 ![⟨(2629 / 900), (9337 / 3150), 5, 2, 0, false⟩, ⟨(9337 / 3150), (64919 / 21600), 9, 1, 0, false⟩, ⟨(2629 / 900), (9337 / 3150), 5, 2, 1, false⟩, ⟨(9337 / 3150), (64919 / 21600), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(2323 / 900), (4133 / 1575), 6, 2, 0, false⟩, ⟨(24937 / 9450), (502 / 189), 2, 3, 0, false⟩, ⟨(2323 / 900), (4133 / 1575), 6, 2, 1, false⟩, ⟨(24937 / 9450), (502 / 189), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(4493 / 1800), (7963 / 3150), 10, 1, 0, false⟩, ⟨(1779 / 700), (9289 / 3600), 6, 2, 0, false⟩, ⟨(4493 / 1800), (7963 / 3150), 10, 1, 1, false⟩, ⟨(1779 / 700), (9289 / 3600), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(2657 / 1800), (9337 / 6300), 5, 4, 0, false⟩, ⟨(9337 / 6300), (1439 / 945), 7, 3, 0, false⟩, ⟨(1439 / 945), (1123 / 720), 9, 2, 0, false⟩, ⟨(2657 / 1800), (9337 / 6300), 5, 4, 1, false⟩, ⟨(9337 / 6300), (1439 / 945), 7, 3, 1, false⟩, ⟨(1439 / 945), (1123 / 720), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(1327 / 360), (6124 / 1575), 8, 1, 0, false⟩, ⟨(24937 / 6300), (251 / 63), 2, 2, 0, false⟩, ⟨(1327 / 360), (6124 / 1575), 8, 1, 1, false⟩, ⟨(24937 / 6300), (251 / 63), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(1327 / 360), (27763 / 7200), 8, 1, 0, false⟩, ⟨(1327 / 360), (27763 / 7200), 8, 1, 1, false⟩], .basic (.sublevel [29, 31] 11), .basic (.window [5, 9, 14]), .basic (.window [1, 31, 31, 31, 31]), .basic (.sublevel [22, 30] 3), .basic (.window [1, 5, 22])]
  weight := ![(6 / 13), (6 / 13), (6 / 13), (1 / 13), (8 / 13), (9 / 26), 1, (7 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (1 / 13), (7 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (17 / 25)
  high := (1837 / 2700)

theorem sixPhase036_verified : sixPhase036.Verified ((18059 / 18720) : ℚ) := by
  decide +kernel

theorem sixPhase036_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((17 / 25) : ℚ) : ℝ)≤A) (hr : A≤(((1837 / 2700) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase036_verified hl hr p src prof mono hzero).trans
    (show (((18059 / 18720) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase036, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase037 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.mono 30 31), .basic (.span 40), .reduced 39 1 1 (by decide) 18 ![⟨(12469 / 17325), (3013 / 4158), 2, 11, 0, false⟩, ⟨(3013 / 4158), (137791 / 189000), 3, 10, 0, false⟩, ⟨(137791 / 189000), (10411 / 14175), 4, 9, 0, false⟩, ⟨(10411 / 14175), (112073 / 151200), 5, 8, 0, false⟩, ⟨(112073 / 151200), (49607 / 66150), 6, 7, 0, false⟩, ⟨(49607 / 66150), (1919 / 2520), 7, 6, 0, false⟩, ⟨(1919 / 2520), (18374 / 23625), 8, 5, 0, false⟩, ⟨(18374 / 23625), (12469 / 15750), 9, 4, 0, false⟩, ⟨(12469 / 15750), (317 / 400), 2, 10, 0, false⟩, ⟨(12469 / 17325), (3013 / 4158), 2, 11, 1, false⟩, ⟨(3013 / 4158), (137791 / 189000), 3, 10, 1, false⟩, ⟨(137791 / 189000), (10411 / 14175), 4, 9, 1, false⟩, ⟨(10411 / 14175), (112073 / 151200), 5, 8, 1, false⟩, ⟨(112073 / 151200), (49607 / 66150), 6, 7, 1, false⟩, ⟨(49607 / 66150), (1919 / 2520), 7, 6, 1, false⟩, ⟨(1919 / 2520), (18374 / 23625), 8, 5, 1, false⟩, ⟨(18374 / 23625), (12469 / 15750), 9, 4, 1, false⟩, ⟨(12469 / 15750), (317 / 400), 2, 10, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(31541 / 10800), (112073 / 37800), 5, 2, 0, false⟩, ⟨(112073 / 37800), (32453 / 10800), 9, 1, 0, false⟩, ⟨(31541 / 10800), (112073 / 37800), 5, 2, 1, false⟩, ⟨(112073 / 37800), (32453 / 10800), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9289 / 3600), (49607 / 18900), 6, 2, 0, false⟩, ⟨(12469 / 4725), (3013 / 1134), 2, 3, 0, false⟩, ⟨(9289 / 3600), (49607 / 18900), 6, 2, 1, false⟩, ⟨(12469 / 4725), (3013 / 1134), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(53897 / 21600), (1327 / 525), 10, 1, 0, false⟩, ⟨(2669 / 1050), (4643 / 1800), 6, 2, 0, false⟩, ⟨(53897 / 21600), (1327 / 525), 10, 1, 1, false⟩, ⟨(2669 / 1050), (4643 / 1800), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(31853 / 21600), (112073 / 75600), 5, 4, 0, false⟩, ⟨(112073 / 75600), (1919 / 1260), 7, 3, 0, false⟩, ⟨(1919 / 1260), (187 / 120), 9, 2, 0, false⟩, ⟨(31853 / 21600), (112073 / 75600), 5, 4, 1, false⟩, ⟨(112073 / 75600), (1919 / 1260), 7, 3, 1, false⟩, ⟨(1919 / 1260), (187 / 120), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(15923 / 4320), (18374 / 4725), 8, 1, 0, false⟩, ⟨(12469 / 3150), (3013 / 756), 2, 2, 0, false⟩, ⟨(15923 / 4320), (18374 / 4725), 8, 1, 1, false⟩, ⟨(12469 / 3150), (3013 / 756), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(15923 / 4320), (4627 / 1200), 8, 1, 0, false⟩, ⟨(15923 / 4320), (4627 / 1200), 8, 1, 1, false⟩], .basic (.window [5, 9, 14]), .basic (.window [5, 9, 31, 31]), .basic (.window [0, 31, 31, 31, 31]), .basic (.sublevel [22, 30] 3), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (7 / 13), (9 / 26), 1, (6 / 13), (1 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (6 / 13), (1 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1837 / 2700)
  high := (919 / 1350)

theorem sixPhase037_verified : sixPhase037.Verified ((62340907 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase037_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1837 / 2700) : ℚ) : ℝ)≤A) (hr : A≤(((919 / 1350) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase037_verified hl hr p src prof mono hzero).trans
    (show (((62340907 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase037, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase038 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(2771 / 3850), (137 / 189), 2, 11, 0, false⟩, ⟨(137 / 189), (68917 / 94500), 3, 10, 0, false⟩, ⟨(68917 / 94500), (10414 / 14175), 4, 9, 0, false⟩, ⟨(10414 / 14175), (56051 / 75600), 5, 8, 0, false⟩, ⟨(56051 / 75600), (24809 / 33075), 6, 7, 0, false⟩, ⟨(24809 / 33075), (2879 / 3780), 7, 6, 0, false⟩, ⟨(2879 / 3780), (18376 / 23625), 8, 5, 0, false⟩, ⟨(18376 / 23625), (5693 / 7200), 9, 4, 0, false⟩, ⟨(2771 / 3850), (137 / 189), 2, 11, 1, false⟩, ⟨(137 / 189), (68917 / 94500), 3, 10, 1, false⟩, ⟨(68917 / 94500), (10414 / 14175), 4, 9, 1, false⟩, ⟨(10414 / 14175), (56051 / 75600), 5, 8, 1, false⟩, ⟨(56051 / 75600), (24809 / 33075), 6, 7, 1, false⟩, ⟨(24809 / 33075), (2879 / 3780), 7, 6, 1, false⟩, ⟨(2879 / 3780), (18376 / 23625), 8, 5, 1, false⟩, ⟨(18376 / 23625), (5693 / 7200), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(15767 / 5400), (56051 / 18900), 5, 2, 0, false⟩, ⟨(56051 / 18900), (21631 / 7200), 9, 1, 0, false⟩, ⟨(15767 / 5400), (56051 / 18900), 5, 2, 1, false⟩, ⟨(56051 / 18900), (21631 / 7200), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(4643 / 1800), (24809 / 9450), 6, 2, 0, false⟩, ⟨(2771 / 1050), (1507 / 567), 2, 3, 0, false⟩, ⟨(4643 / 1800), (24809 / 9450), 6, 2, 1, false⟩, ⟨(2771 / 1050), (1507 / 567), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(26939 / 10800), (7961 / 3150), 10, 1, 0, false⟩, ⟨(5339 / 2100), (9283 / 3600), 6, 2, 0, false⟩, ⟨(26939 / 10800), (7961 / 3150), 10, 1, 1, false⟩, ⟨(5339 / 2100), (9283 / 3600), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(15911 / 10800), (56051 / 37800), 5, 4, 0, false⟩, ⟨(56051 / 37800), (2879 / 1890), 7, 3, 0, false⟩, ⟨(2879 / 1890), (1121 / 720), 9, 2, 0, false⟩, ⟨(15911 / 10800), (56051 / 37800), 5, 4, 1, false⟩, ⟨(56051 / 37800), (2879 / 1890), 7, 3, 1, false⟩, ⟨(2879 / 1890), (1121 / 720), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(7961 / 2160), (18376 / 4725), 8, 1, 0, false⟩, ⟨(2771 / 700), (1507 / 378), 2, 2, 0, false⟩, ⟨(7961 / 2160), (18376 / 4725), 8, 1, 1, false⟩, ⟨(2771 / 700), (1507 / 378), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(7961 / 2160), (27761 / 7200), 8, 1, 0, false⟩, ⟨(7961 / 2160), (27761 / 7200), 8, 1, 1, false⟩], .basic (.window [5, 9, 14]), .basic (.window [5, 9, 31, 31]), .basic (.window [0, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (7 / 13), (9 / 26), 1, (6 / 13), (1 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (6 / 13), (1 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (919 / 1350)
  high := (613 / 900)

theorem sixPhase038_verified : sixPhase038.Verified ((62107379 / 64864800) : ℚ) := by
  decide +kernel

theorem sixPhase038_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((919 / 1350) : ℚ) : ℝ)≤A) (hr : A≤(((613 / 900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase038_verified hl hr p src prof mono hzero).trans
    (show (((62107379 / 64864800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase038, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase039 : SixPhaseCertificate 20 41 8 1 where
  rows := ![.basic (.mono 3 4), .basic (.mono 11 12), .basic (.mono 12 13), .basic (.mono 13 14), .basic (.span 40), .reduced 39 1 1 (by decide) 16 ![⟨(2494 / 3465), (335 / 462), 2, 11, 0, false⟩, ⟨(335 / 462), (45959 / 63000), 3, 10, 0, false⟩, ⟨(45959 / 63000), (10417 / 14175), 4, 9, 0, false⟩, ⟨(10417 / 14175), (4153 / 5600), 5, 8, 0, false⟩, ⟨(4153 / 5600), (16543 / 22050), 6, 7, 0, false⟩, ⟨(16543 / 22050), (5759 / 7560), 7, 6, 0, false⟩, ⟨(5759 / 7560), (2042 / 2625), 8, 5, 0, false⟩, ⟨(2042 / 2625), (71 / 90), 9, 4, 0, false⟩, ⟨(2494 / 3465), (335 / 462), 2, 11, 1, false⟩, ⟨(335 / 462), (45959 / 63000), 3, 10, 1, false⟩, ⟨(45959 / 63000), (10417 / 14175), 4, 9, 1, false⟩, ⟨(10417 / 14175), (4153 / 5600), 5, 8, 1, false⟩, ⟨(4153 / 5600), (16543 / 22050), 6, 7, 1, false⟩, ⟨(16543 / 22050), (5759 / 7560), 7, 6, 1, false⟩, ⟨(5759 / 7560), (2042 / 2625), 8, 5, 1, false⟩, ⟨(2042 / 2625), (71 / 90), 9, 4, 1, false⟩], .basic (.phase 0 1 5 (by decide)), .reduced 8 1 4 (by decide) 0 ![], .reduced 13 1 4 (by decide) 4 ![⟨(3503 / 1200), (4153 / 1400), 5, 2, 0, false⟩, ⟨(4153 / 1400), (811 / 270), 9, 1, 0, false⟩, ⟨(3503 / 1200), (4153 / 1400), 5, 2, 1, false⟩, ⟨(4153 / 1400), (811 / 270), 9, 1, 1, false⟩], .reduced 17 1 3 (by decide) 4 ![⟨(9283 / 3600), (16543 / 6300), 6, 2, 0, false⟩, ⟨(2494 / 945), (335 / 126), 2, 3, 0, false⟩, ⟨(9283 / 3600), (16543 / 6300), 6, 2, 1, false⟩, ⟨(2494 / 945), (335 / 126), 2, 3, 1, false⟩], .reduced 18 1 3 (by decide) 4 ![⟨(17953 / 7200), (796 / 315), 10, 1, 0, false⟩, ⟨(89 / 35), (116 / 45), 6, 2, 0, false⟩, ⟨(17953 / 7200), (796 / 315), 10, 1, 1, false⟩, ⟨(89 / 35), (116 / 45), 6, 2, 1, false⟩], .reduced 30 1 2 (by decide) 6 ![⟨(10597 / 7200), (4153 / 2800), 5, 4, 0, false⟩, ⟨(4153 / 2800), (5759 / 3780), 7, 3, 0, false⟩, ⟨(5759 / 3780), (14 / 9), 9, 2, 0, false⟩, ⟨(10597 / 7200), (4153 / 2800), 5, 4, 1, false⟩, ⟨(4153 / 2800), (5759 / 3780), 7, 3, 1, false⟩, ⟨(5759 / 3780), (14 / 9), 9, 2, 1, false⟩], .early 40, .reduced 0 5 5 (by decide) 4 ![⟨(1769 / 480), (2042 / 525), 8, 1, 0, false⟩, ⟨(1247 / 315), (335 / 84), 2, 2, 0, false⟩, ⟨(1769 / 480), (2042 / 525), 8, 1, 1, false⟩, ⟨(1247 / 315), (335 / 84), 2, 2, 1, false⟩], .reduced 3 2 5 (by decide) 2 ![⟨(1769 / 480), (347 / 90), 8, 1, 0, false⟩, ⟨(1769 / 480), (347 / 90), 8, 1, 1, false⟩], .basic (.window [5, 9, 14]), .basic (.window [5, 9, 31, 31]), .basic (.window [0, 31, 31, 31, 31]), .basic (.sublevel [22, 31] 4), .basic (.window [1, 5, 22])]
  weight := ![(7 / 13), (7 / 13), (7 / 13), (7 / 13), (9 / 26), 1, (6 / 13), (1 / 13), 1, (7 / 13), (7 / 13), 1, (43 / 26), (6 / 13), (7 / 13), (6 / 13), (1 / 13), (1 / 13), (7 / 13), (6 / 13)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (613 / 900)
  high := (92 / 135)

theorem sixPhase039_verified : sixPhase039.Verified ((1586509 / 1663200) : ℚ) := by
  decide +kernel

theorem sixPhase039_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((613 / 900) : ℚ) : ℝ)≤A) (hr : A≤(((92 / 135) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 1)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase039_verified hl hr p src prof mono hzero).trans
    (show (((1586509 / 1663200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase039, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
