import JSP000299.Certificates.SixPhaseFastCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def sixPhase050 : SixPhaseCertificate 25 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 15 16), .basic (.mono 16 17), .basic (.mono 17 18), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 24 25), .basic (.mono 25 26), .basic (.mono 29 30), .basic (.span 41), .basic (.endpointHigh 41 11 3), .reduced 0 1 6 (by decide) 1 ![⟨(145 / 36), (37 / 9), 7, 1, 1, false⟩], .reduced 1 1 5 (by decide) 3 ![⟨(71 / 18), (251 / 63), 2, 2, 0, false⟩, ⟨(71 / 18), (251 / 63), 2, 2, 1, false⟩, ⟨(39613 / 9900), (106333 / 26400), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(115 / 36), (8653 / 2640), 4, 2, 0, false⟩, ⟨(115 / 36), (8653 / 2640), 4, 2, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(22 / 9), (66727 / 26400), 6, 2, 0, false⟩, ⟨(22 / 9), (66727 / 26400), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(85 / 36), (7859 / 3300), 10, 1, 0, false⟩, ⟨(7859 / 3300), (9679 / 3960), 6, 2, 0, false⟩, ⟨(85 / 36), (460 / 189), 3, 3, 1, false⟩, ⟨(460 / 189), (9679 / 3960), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(29 / 18), (209 / 126), 4, 4, 0, false⟩, ⟨(209 / 126), (134171 / 79200), 6, 3, 0, false⟩, ⟨(29 / 18), (209 / 126), 4, 4, 1, false⟩, ⟨(209 / 126), (134171 / 79200), 8, 2, 1, false⟩], .basic (.sublevel [29, 30] 9), .basic (.window [8, 9, 11]), .basic (.sublevel [38, 38] 26), .basic (.window [2, 2, 24]), .basic (.window [15, 21, 21, 21])]
  weight := ![(1 / 2), (1 / 2), (1 / 2), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 2), (1 / 2), (1 / 2), (13 / 112), (99 / 112), 1, 1, 1, 1, 1, 1, (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2 / 3)
  high := (6601 / 9900)

theorem sixPhase050_verified : sixPhase050.Verified ((1035827 / 1108800) : ℚ) := by
  exact (show sixPhase050.FastVerified ((1035827 / 1108800) : ℚ) from by decide +kernel).toVerified

theorem sixPhase050_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2 / 3) : ℚ) : ℝ)≤A) (hr : A≤(((6601 / 9900) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase050_verified hl hr p src prof mono hzero).trans
    (show (((1035827 / 1108800) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase050, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase051 : SixPhaseCertificate 20 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 24 25), .basic (.mono 25 26), .basic (.mono 26 27), .basic (.mono 27 28), .basic (.mono 28 29), .basic (.mono 29 30), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(106333 / 26400), (37 / 9), 7, 1, 1, false⟩], .reduced 1 1 5 (by decide) 3 ![⟨(156199 / 39600), (7889 / 1980), 2, 2, 0, false⟩, ⟨(156199 / 39600), (7889 / 1980), 2, 2, 1, false⟩, ⟨(19813 / 4950), (159499 / 39600), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22999 / 7200), (12979 / 3960), 4, 2, 0, false⟩, ⟨(22999 / 7200), (12979 / 3960), 4, 2, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9679 / 3960), (100081 / 39600), 6, 2, 0, false⟩, ⟨(9679 / 3960), (100081 / 39600), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186979 / 79200), (9171 / 3850), 10, 1, 0, false⟩, ⟨(9171 / 3850), (1613 / 660), 6, 2, 0, false⟩, ⟨(186979 / 79200), (72289 / 29700), 3, 3, 1, false⟩, ⟨(72289 / 29700), (1613 / 660), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12757 / 7920), (2737 / 1650), 4, 4, 0, false⟩, ⟨(2737 / 1650), (22357 / 13200), 6, 3, 0, false⟩, ⟨(12757 / 7920), (2737 / 1650), 4, 4, 1, false⟩, ⟨(2737 / 1650), (22357 / 13200), 8, 2, 1, false⟩], .basic (.sublevel [30, 30] 10), .basic (.window [8, 9, 11]), .basic (.sublevel [21, 38] 9), .basic (.window [2, 2, 24])]
  weight := ![(3 / 4), (1 / 2), (1 / 4), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), 1, 1, 1, 1, 1, 1, 1, (1 / 4), (3 / 4), 1, (1 / 2)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (6601 / 9900)
  high := (3301 / 4950)

theorem sixPhase051_verified : sixPhase051.Verified ((147967 / 158400) : ℚ) := by
  exact (show sixPhase051.FastVerified ((147967 / 158400) : ℚ) from by decide +kernel).toVerified

theorem sixPhase051_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((6601 / 9900) : ℚ) : ℝ)≤A) (hr : A≤(((3301 / 4950) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase051_verified hl hr p src prof mono hzero).trans
    (show (((147967 / 158400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase051, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase052 : SixPhaseCertificate 22 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(159499 / 39600), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(3833 / 1200), (25957 / 7920), 4, 2, 0, false⟩, ⟨(3833 / 1200), (25957 / 7920), 4, 2, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(1613 / 660), (200143 / 79200), 6, 2, 0, false⟩, ⟨(1613 / 660), (200143 / 79200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(93479 / 39600), (55039 / 23100), 10, 1, 0, false⟩, ⟨(55039 / 23100), (9677 / 3960), 6, 2, 0, false⟩, ⟨(93479 / 39600), (84341 / 34650), 3, 3, 1, false⟩, ⟨(84341 / 34650), (9677 / 3960), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(6377 / 3960), (57479 / 34650), 4, 4, 0, false⟩, ⟨(57479 / 34650), (134113 / 79200), 6, 3, 0, false⟩, ⟨(6377 / 3960), (57479 / 34650), 4, 4, 1, false⟩, ⟨(57479 / 34650), (134113 / 79200), 8, 2, 1, false⟩], .reduced 1 2 5 (by decide) 4 ![⟨(152897 / 39600), (30071 / 7700), 8, 1, 0, false⟩, ⟨(30071 / 7700), (27613 / 6930), 2, 2, 0, false⟩, ⟨(30071 / 7700), (27613 / 6930), 2, 2, 1, false⟩, ⟨(13213 / 3300), (318997 / 79200), 7, 1, 1, false⟩], .reduced 1 3 5 (by decide) 4 ![⟨(37399 / 9900), (30071 / 7700), 8, 1, 0, false⟩, ⟨(30071 / 7700), (27613 / 6930), 2, 2, 0, false⟩, ⟨(30071 / 7700), (27613 / 6930), 2, 2, 1, false⟩, ⟨(13213 / 3300), (318997 / 79200), 7, 1, 1, false⟩], .basic (.sublevel [28, 30] 8), .basic (.window [8, 9, 11]), .basic (.window [26, 30, 30, 30, 30, 30]), .basic (.sublevel [21, 38] 9), .basic (.sublevel [38, 38] 26), .basic (.window [3, 4, 21])]
  weight := ![(11 / 24), (23 / 48), (13 / 24), (1 / 2), (1 / 16), (1 / 16), (1 / 16), (1 / 16), 1, 1, (1 / 16), (9 / 16), 1, 1, (1 / 2), (1 / 2), (1 / 16), (25 / 48), (3 / 16), (1 / 2), (1 / 4), (1 / 2)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (3301 / 4950)
  high := (2201 / 3300)

theorem sixPhase052_verified : sixPhase052.Verified ((25255561 / 26611200) : ℚ) := by
  exact (show sixPhase052.FastVerified ((25255561 / 26611200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase052_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((3301 / 4950) : ℚ) : ℝ)≤A) (hr : A≤(((2201 / 3300) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase052_verified hl hr p src prof mono hzero).trans
    (show (((25255561 / 26611200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase052, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase053 : SixPhaseCertificate 23 42 8 2 where
  rows := ![.basic (.mono 8 9), .basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 34 35), .basic (.mono 35 36), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(318997 / 79200), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(22997 / 7200), (721 / 220), 4, 2, 0, false⟩, ⟨(22997 / 7200), (721 / 220), 4, 2, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(9677 / 3960), (5559 / 2200), 6, 2, 0, false⟩, ⟨(9677 / 3960), (5559 / 2200), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(186937 / 79200), (13763 / 5775), 10, 1, 0, false⟩, ⟨(13763 / 5775), (2419 / 990), 6, 2, 0, false⟩, ⟨(186937 / 79200), (506069 / 207900), 3, 3, 1, false⟩, ⟨(506069 / 207900), (2419 / 990), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(12751 / 7920), (57481 / 34650), 4, 4, 0, false⟩, ⟨(57481 / 34650), (33521 / 19800), 6, 3, 0, false⟩, ⟨(12751 / 7920), (57481 / 34650), 4, 4, 1, false⟩, ⟨(57481 / 34650), (33521 / 19800), 8, 2, 1, false⟩], .reduced 1 2 5 (by decide) 4 ![⟨(305791 / 79200), (67663 / 17325), 8, 1, 0, false⟩, ⟨(67663 / 17325), (55229 / 13860), 2, 2, 0, false⟩, ⟨(67663 / 17325), (55229 / 13860), 2, 2, 1, false⟩, ⟨(9913 / 2475), (8861 / 2200), 7, 1, 1, false⟩], .reduced 1 3 5 (by decide) 4 ![⟨(74797 / 19800), (67663 / 17325), 8, 1, 0, false⟩, ⟨(67663 / 17325), (55229 / 13860), 2, 2, 0, false⟩, ⟨(67663 / 17325), (55229 / 13860), 2, 2, 1, false⟩, ⟨(9913 / 2475), (8861 / 2200), 7, 1, 1, false⟩], .basic (.sublevel [28, 30] 8), .basic (.window [8, 9, 11]), .basic (.window [7, 30, 30, 30, 30]), .basic (.sublevel [21, 38] 9), .basic (.sublevel [38, 38] 26), .basic (.window [3, 4, 21]), .basic (.sublevel [30, 38, 38] 7)]
  weight := ![(11 / 24), (23 / 48), (13 / 24), (1 / 2), (1 / 16), (1 / 16), (1 / 16), (1 / 16), 1, 1, (1 / 16), (9 / 16), 1, 1, (1 / 2), (1 / 2), (1 / 16), (25 / 48), (3 / 16), (1 / 2), (1 / 16), (1 / 2), (3 / 16)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (2201 / 3300)
  high := (1651 / 2475)

theorem sixPhase053_verified : sixPhase053.Verified ((400907 / 422400) : ℚ) := by
  exact (show sixPhase053.FastVerified ((400907 / 422400) : ℚ) from by decide +kernel).toVerified

theorem sixPhase053_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((2201 / 3300) : ℚ) : ℝ)≤A) (hr : A≤(((1651 / 2475) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase053_verified hl hr p src prof mono hzero).trans
    (show (((400907 / 422400) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase053, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def sixPhase054 : SixPhaseCertificate 24 42 8 2 where
  rows := ![.basic (.mono 9 10), .basic (.mono 10 11), .basic (.mono 11 12), .basic (.mono 18 19), .basic (.mono 19 20), .basic (.mono 20 21), .basic (.mono 34 35), .basic (.mono 35 36), .basic (.span 41), .reduced 0 1 6 (by decide) 1 ![⟨(8861 / 2200), (37 / 9), 7, 1, 1, false⟩], .reduced 10 1 4 (by decide) 2 ![⟨(5749 / 1800), (5191 / 1584), 4, 2, 0, false⟩, ⟨(5749 / 1800), (5191 / 1584), 4, 2, 1, false⟩], .reduced 19 1 3 (by decide) 2 ![⟨(2419 / 990), (40021 / 15840), 6, 2, 0, false⟩, ⟨(2419 / 990), (40021 / 15840), 6, 2, 1, false⟩], .reduced 20 1 3 (by decide) 4 ![⟨(46729 / 19800), (3671 / 1540), 10, 1, 0, false⟩, ⟨(3671 / 1540), (215 / 88), 6, 2, 0, false⟩, ⟨(46729 / 19800), (126523 / 51975), 3, 3, 1, false⟩, ⟨(126523 / 51975), (215 / 88), 6, 2, 1, false⟩], .reduced 29 1 2 (by decide) 4 ![⟨(3187 / 1980), (6387 / 3850), 4, 4, 0, false⟩, ⟨(6387 / 3850), (2979 / 1760), 6, 3, 0, false⟩, ⟨(3187 / 1980), (6387 / 3850), 4, 4, 1, false⟩, ⟨(6387 / 3850), (2979 / 1760), 8, 2, 1, false⟩], .reduced 1 2 5 (by decide) 4 ![⟨(76447 / 19800), (54133 / 13860), 8, 1, 0, false⟩, ⟨(54133 / 13860), (13808 / 3465), 2, 2, 0, false⟩, ⟨(54133 / 13860), (13808 / 3465), 2, 2, 1, false⟩, ⟨(7933 / 1980), (63799 / 15840), 7, 1, 1, false⟩], .reduced 1 3 5 (by decide) 4 ![⟨(6233 / 1650), (54133 / 13860), 8, 1, 0, false⟩, ⟨(54133 / 13860), (13808 / 3465), 2, 2, 0, false⟩, ⟨(54133 / 13860), (13808 / 3465), 2, 2, 1, false⟩, ⟨(7933 / 1980), (63799 / 15840), 7, 1, 1, false⟩], .basic (.sublevel [28, 30] 8), .basic (.window [8, 9, 11]), .basic (.window [7, 30, 30, 30, 30]), .basic (.sublevel [20, 38] 8), .basic (.sublevel [21, 38] 9), .basic (.sublevel [38, 38] 26), .basic (.window [3, 4, 21]), .basic (.sublevel [30, 38, 38] 7)]
  weight := ![(23 / 48), (13 / 24), (1 / 2), (1 / 16), (1 / 16), (11 / 24), (1 / 16), (1 / 16), 1, 1, (1 / 16), (9 / 16), 1, 1, (1 / 2), (1 / 2), (1 / 16), (25 / 48), (3 / 16), (11 / 24), (1 / 24), (1 / 16), (1 / 2), (3 / 16)]
  measured := [0, 8, 16, 24, 32, 40]
  low := (1651 / 2475)
  high := (1321 / 1980)

theorem sixPhase054_verified : sixPhase054.Verified ((25258721 / 26611200) : ℚ) := by
  exact (show sixPhase054.FastVerified ((25258721 / 26611200) : ℚ) from by decide +kernel).toVerified

theorem sixPhase054_upper
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    (hl : (((1651 / 2475) : ℚ) : ℝ)≤A) (hr : A≤(((1321 / 1980) : ℚ) : ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A 2)
    (prof : TruePhaseProfile (28/3) (37/9) A 8 (aperyMass F A ∘ phaseTime (37/9) A 8))
    (mono : Monotone (aperyMass F A)) (hzero : F (37/9-6*A)=0) :
    (∑ j∈Finset.range 6,(aperyMass F A ∘ phaseTime (37/9) A 8) (8*j))≤1 := by
  have H := (SixPhaseCertificate.sound sixPhase054_verified hl hr p src prof mono hzero).trans
    (show (((25258721 / 26611200) : ℚ) : ℝ)≤1 by norm_num)
  simpa [sixPhase054, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
