import JSP000299.Certificates.FastSparse
import JSP000299.Certificates.CentralSparseFamilyRaw

/-!
True central layer-four grid box `(a,m,H)=(135,148,144)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparseH144A135M148

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 162 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 294, 315, 316, 317, 318, 319, 320, 321, 322, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443]

def cert : SparseDual 162 162 where
  rows := ![
    [(0, 1), (1, (-1))], -- L125: unit-step density capacity
    [(1, 1), (2, (-1))], -- L125: unit-step density capacity
    [(2, 1), (3, (-1))], -- L125: unit-step density capacity
    [(3, 1), (4, (-1))], -- L125: unit-step density capacity
    [(4, 1), (5, (-1))], -- L125: unit-step density capacity
    [(5, 1), (6, (-1))], -- L125: unit-step density capacity
    [(6, 1), (7, (-1))], -- L125: unit-step density capacity
    [(7, 1), (8, (-1))], -- L125: unit-step density capacity
    [(9, 1), (10, (-1))], -- L125: unit-step density capacity
    [(10, 1), (11, (-1))], -- L125: unit-step density capacity
    [(11, 1), (12, (-1))], -- L125: unit-step density capacity
    [(12, 1), (13, (-1))], -- L125: unit-step density capacity
    [(13, 1), (14, (-1))], -- L125: unit-step density capacity
    [(14, 1), (15, (-1))], -- L125: unit-step density capacity
    [(15, 1), (16, (-1))], -- L125: unit-step density capacity
    [(16, 1), (17, (-1))], -- L125: unit-step density capacity
    [(17, 1), (18, (-1))], -- L125: unit-step density capacity
    [(18, 1), (19, (-1))], -- L125: unit-step density capacity
    [(19, 1), (20, (-1))], -- L125: unit-step density capacity
    [(21, (-1)), (22, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(22, (-1)), (23, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(23, (-1)), (24, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(24, (-1)), (25, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(25, (-1)), (26, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(26, (-1)), (27, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(27, (-1)), (28, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(28, (-1)), (29, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(29, (-1)), (30, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(30, (-1)), (31, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(31, (-1)), (32, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(32, (-1)), (33, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(33, (-1)), (34, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(34, (-1)), (35, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(35, (-1)), (36, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(36, (-1)), (37, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(37, (-1)), (38, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(38, (-1)), (39, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(39, (-1)), (40, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(40, (-1)), (41, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(41, (-1)), (42, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(42, (-1)), (43, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(43, (-1)), (44, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(44, (-1)), (45, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(45, (-1)), (46, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(46, (-1)), (47, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(47, (-1)), (48, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(48, (-1)), (49, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(49, (-1)), (50, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(50, (-1)), (51, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(51, (-1)), (52, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(52, (-1)), (53, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(53, (-1)), (54, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(54, (-1)), (55, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(56, 1), (57, (-1))], -- L125: unit-step density capacity
    [(57, 1), (58, (-1))], -- L125: unit-step density capacity
    [(58, 1), (59, (-1))], -- L125: unit-step density capacity
    [(59, 1), (60, (-1))], -- L125: unit-step density capacity
    [(60, 1), (61, (-1))], -- L125: unit-step density capacity
    [(61, 1), (62, (-1))], -- L125: unit-step density capacity
    [(62, 1), (63, (-1))], -- L125: unit-step density capacity
    [(63, 1), (64, (-1))], -- L125: unit-step density capacity
    [(64, 1), (65, (-1))], -- L125: unit-step density capacity
    [(65, 1), (66, (-1))], -- L125: unit-step density capacity
    [(66, 1), (67, (-1))], -- L125: unit-step density capacity
    [(67, 1), (68, (-1))], -- L125: unit-step density capacity
    [(68, 1), (69, (-1))], -- L125: unit-step density capacity
    [(69, 1), (70, (-1))], -- L125: unit-step density capacity
    [(70, 1), (71, (-1))], -- L125: unit-step density capacity
    [(71, 1), (72, (-1))], -- L125: unit-step density capacity
    [(72, 1), (73, (-1))], -- L125: unit-step density capacity
    [(73, 1), (74, (-1))], -- L125: unit-step density capacity
    [(74, 1), (75, (-1))], -- L125: unit-step density capacity
    [(75, 1), (76, (-1))], -- L125: unit-step density capacity
    [(76, 1), (77, (-1))], -- L125: unit-step density capacity
    [(77, 1), (78, (-1))], -- L125: unit-step density capacity
    [(78, 1), (79, (-1))], -- L125: unit-step density capacity
    [(79, 1), (80, (-1))], -- L125: unit-step density capacity
    [(80, 1), (81, (-1))], -- L125: unit-step density capacity
    [(81, 1), (82, (-1))], -- L125: unit-step density capacity
    [(82, 1), (83, (-1))], -- L125: unit-step density capacity
    [(83, 1), (84, (-1))], -- L125: unit-step density capacity
    [(84, 1), (85, (-1))], -- L125: unit-step density capacity
    [(85, 1), (86, (-1))], -- L125: unit-step density capacity
    [(86, 1), (87, (-1))], -- L125: unit-step density capacity
    [(87, 1), (88, (-1))], -- L125: unit-step density capacity
    [(89, 1), (90, (-1))], -- L149: true Lev forbidden slice
    [(90, 1), (91, (-1))], -- L149: true Lev forbidden slice
    [(91, 1), (92, (-1))], -- L149: true Lev forbidden slice
    [(92, 1), (93, (-1))], -- L149: true Lev forbidden slice
    [(93, 1), (94, (-1))], -- L149: true Lev forbidden slice
    [(94, 1), (95, (-1))], -- L149: true Lev forbidden slice
    [(95, 1), (96, (-1))], -- L149: true Lev forbidden slice
    [(96, 1), (97, (-1))], -- L149: true Lev forbidden slice
    [(97, 1), (98, (-1))], -- L149: true Lev forbidden slice
    [(98, 1), (99, (-1))], -- L149: true Lev forbidden slice
    [(99, 1), (100, (-1))], -- L149: true Lev forbidden slice
    [(100, 1), (101, (-1))], -- L149: true Lev forbidden slice
    [(101, 1), (102, (-1))], -- L149: true Lev forbidden slice
    [(102, 1), (103, (-1))], -- L149: true Lev forbidden slice
    [(103, 1), (104, (-1))], -- L149: true Lev forbidden slice
    [(104, 1), (105, (-1))], -- L149: true Lev forbidden slice
    [(105, 1), (106, (-1))], -- L149: true Lev forbidden slice
    [(106, 1), (107, (-1))], -- L149: true Lev forbidden slice
    [(107, 1), (108, (-1))], -- L149: true Lev forbidden slice
    [(108, 1), (109, (-1))], -- L149: true Lev forbidden slice
    [(109, 1), (110, (-1))], -- L149: true Lev forbidden slice
    [(110, 1), (111, (-1))], -- L149: true Lev forbidden slice
    [(111, 1), (112, (-1))], -- L149: true Lev forbidden slice
    [(112, 1), (113, (-1))], -- L149: true Lev forbidden slice
    [(113, 1), (114, (-1))], -- L149: true Lev forbidden slice
    [(114, 1), (115, (-1))], -- L149: true Lev forbidden slice
    [(115, 1), (116, (-1))], -- L149: true Lev forbidden slice
    [(118, 1), (119, (-1))], -- L125: unit-step density capacity
    [(119, 1), (120, (-1))], -- L125: unit-step density capacity
    [(120, 1), (121, (-1))], -- L125: unit-step density capacity
    [(121, 1), (122, (-1))], -- L125: unit-step density capacity
    [(122, 1), (123, (-1))], -- L125: unit-step density capacity
    [(123, 1), (124, (-1))], -- L125: unit-step density capacity
    [(124, 1), (125, (-1))], -- L125: unit-step density capacity
    [(126, (-1)), (127, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(126, 1)], -- L151: sparse early mass bound from oriented folds
    [(127, (-1)), (128, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(128, (-1)), (129, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(129, (-1)), (130, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(130, (-1)), (131, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(131, (-1)), (132, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(132, (-1)), (133, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(133, (-1)), (134, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(134, (-1)), (135, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(135, (-1)), (136, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(136, (-1)), (137, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(137, (-1)), (138, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(138, (-1)), (139, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(139, (-1)), (140, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(140, (-1)), (141, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(141, (-1)), (142, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(142, (-1)), (143, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(143, (-1)), (144, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(144, (-1)), (145, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(145, (-1)), (146, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(146, (-1)), (147, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(147, 1), (148, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(148, 1), (149, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(149, 1), (150, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(150, 1), (151, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(151, 1), (152, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(152, 1), (153, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(153, 1), (154, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(154, 1), (155, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(155, 1), (156, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(156, 1), (157, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(157, 1), (158, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(158, 1), (159, (-1))], -- L133: earliest-prefix maximum gap
    [(159, 1), (160, (-1))], -- L133: earliest-prefix maximum gap
    [(160, 1), (161, (-1))], -- L133: earliest-prefix maximum gap
    [(117, (-1)), (125, 1), (126, 1), (161, 1)], -- L168: physical selected-sumset growth
    [(20, 1), (43, 2), (88, (-1)), (89, (-2))], -- L275: true-modulus target window tuple
    [(0, 1), (56, (-1)), (76, 1), (79, 1), (119, (-1)), (122, (-1))], -- L275: true-modulus target window tuple
    [(8, 1), (9, (-1)), (21, 1), (45, (-1))], -- L238: real-anchor target reflection
    [(0, 1), (3, 1), (52, (-1)), (55, (-1)), (117, 1), (147, (-1))], -- L275: true-modulus target window tuple
    [(50, 1), (88, 1), (96, (-1)), (116, 2), (118, (-1)), (141, (-2))], -- L275: true-modulus target window tuple
    [(0, 2), (56, (-2)), (112, 1), (150, (-1))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), 0, (281/2970), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (17/18), (149/144), (13/72), (17/18), (17/18), (149/144)]
  weight := ![(31/60), (31/60), (31/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/60), (11/20), (11/20), (11/30), (11/30), (11/30), (11/30), (11/30), (2/3), (2/3), (1/3), (1/3), (1/3), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (2/15), (2/15), (2/15), (7/60), (7/60), (7/60), (7/60), (7/60), (7/60), (7/60), (7/60), (7/60), (11/30), (11/30), (11/30), (11/30), (11/30), (11/30), (11/30), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (3/5), (3/5), (3/5), (3/5), (3/10), (19/60), (19/60), (19/60), (1/3), (1/3), (1/3), (2/3), (1/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (1/15), (1/15), (1/15), (1/15), (1/15), (1/15), (4/15), (4/15), (4/15), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (11/60), (1/60), (11/60), (1/3), (3/10), (1/15)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

theorem verified : cert.asAffine.Verified ((28507/28512) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((28507/28512) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 162) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparseH144A135M148

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

open Filter Topology

namespace JSP000299.Certificates.CentralSparseH144A135M148

theorem physical (F : ℝ→ℝ) (sP : CentralSparseBox F ((15)/16 : ℝ) ((17)/18 : ℝ) ((37)/36 : ℝ) ((149)/144 : ℝ)) :
    F (37/9 : ℝ) ≤ ((28507)/28512 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  have hn (i : Fin 162) : 0≤p (originalIndex i) := h.nonneg _
  have hc (i : Fin 162) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := h.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/144)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (j : Fin 162) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    fin_cases j
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 1 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((197)/48 : ℝ) ((37)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 1 + ((((-1 : ℚ)) : ℝ) * p 2 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((295)/72 : ℝ) ((197)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 2 + ((((-1 : ℚ)) : ℝ) * p 3 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((589)/144 : ℝ) ((295)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 4 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((49)/12 : ℝ) ((589)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 5 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((587)/144 : ℝ) ((49)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 5 + ((((-1 : ℚ)) : ℝ) * p 6 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((293)/72 : ℝ) ((587)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 6 + ((((-1 : ℚ)) : ℝ) * p 7 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((65)/16 : ℝ) ((293)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 7 + ((((-1 : ℚ)) : ℝ) * p 8 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((73)/18 : ℝ) ((65)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 34 + ((((-1 : ℚ)) : ℝ) * p 35 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((557)/144 : ℝ) ((31)/8 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 35 + ((((-1 : ℚ)) : ℝ) * p 36 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/36 : ℝ) ((557)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 36 + ((((-1 : ℚ)) : ℝ) * p 37 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((185)/48 : ℝ) ((139)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 37 + ((((-1 : ℚ)) : ℝ) * p 38 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((277)/72 : ℝ) ((185)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 38 + ((((-1 : ℚ)) : ℝ) * p 39 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((553)/144 : ℝ) ((277)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 39 + ((((-1 : ℚ)) : ℝ) * p 40 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/6 : ℝ) ((553)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 40 + ((((-1 : ℚ)) : ℝ) * p 41 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((551)/144 : ℝ) ((23)/6 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 41 + ((((-1 : ℚ)) : ℝ) * p 42 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/72 : ℝ) ((551)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 42 + ((((-1 : ℚ)) : ℝ) * p 43 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((61)/16 : ℝ) ((275)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 43 + ((((-1 : ℚ)) : ℝ) * p 44 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/36 : ℝ) ((61)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 44 + ((((-1 : ℚ)) : ℝ) * p 45 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((547)/144 : ℝ) ((137)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 104 + ((((1 : ℚ)) : ℝ) * p 105 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((487)/144 : ℝ) ≤ ((61)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 105 + ((((1 : ℚ)) : ℝ) * p 106 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((27)/8 : ℝ) ≤ ((487)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 106 + ((((1 : ℚ)) : ℝ) * p 107 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((485)/144 : ℝ) ≤ ((27)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 107 + ((((1 : ℚ)) : ℝ) * p 108 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((121)/36 : ℝ) ≤ ((485)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 108 + ((((1 : ℚ)) : ℝ) * p 109 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((161)/48 : ℝ) ≤ ((121)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 109 + ((((1 : ℚ)) : ℝ) * p 110 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((241)/72 : ℝ) ≤ ((161)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 110 + ((((1 : ℚ)) : ℝ) * p 111 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((481)/144 : ℝ) ≤ ((241)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 111 + ((((1 : ℚ)) : ℝ) * p 112 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((10)/3 : ℝ) ≤ ((481)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 112 + ((((1 : ℚ)) : ℝ) * p 113 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((479)/144 : ℝ) ≤ ((10)/3 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 113 + ((((1 : ℚ)) : ℝ) * p 114 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((239)/72 : ℝ) ≤ ((479)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 114 + ((((1 : ℚ)) : ℝ) * p 115 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((53)/16 : ℝ) ≤ ((239)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 115 + ((((1 : ℚ)) : ℝ) * p 116 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((119)/36 : ℝ) ≤ ((53)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 116 + ((((1 : ℚ)) : ℝ) * p 117 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((475)/144 : ℝ) ≤ ((119)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 117 + ((((1 : ℚ)) : ℝ) * p 118 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((79)/24 : ℝ) ≤ ((475)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 118 + ((((1 : ℚ)) : ℝ) * p 119 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((473)/144 : ℝ) ≤ ((79)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 119 + ((((1 : ℚ)) : ℝ) * p 120 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/18 : ℝ) ≤ ((473)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 120 + ((((1 : ℚ)) : ℝ) * p 121 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((157)/48 : ℝ) ≤ ((59)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 121 + ((((1 : ℚ)) : ℝ) * p 122 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((235)/72 : ℝ) ≤ ((157)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 122 + ((((1 : ℚ)) : ℝ) * p 123 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((469)/144 : ℝ) ≤ ((235)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 123 + ((((1 : ℚ)) : ℝ) * p 124 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((13)/4 : ℝ) ≤ ((469)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 124 + ((((1 : ℚ)) : ℝ) * p 125 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((467)/144 : ℝ) ≤ ((13)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 125 + ((((1 : ℚ)) : ℝ) * p 126 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((233)/72 : ℝ) ≤ ((467)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 126 + ((((1 : ℚ)) : ℝ) * p 127 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((155)/48 : ℝ) ≤ ((233)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 127 + ((((1 : ℚ)) : ℝ) * p 128 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((29)/9 : ℝ) ≤ ((155)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 128 + ((((1 : ℚ)) : ℝ) * p 129 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((463)/144 : ℝ) ≤ ((29)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 129 + ((((1 : ℚ)) : ℝ) * p 130 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((77)/24 : ℝ) ≤ ((463)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 130 + ((((1 : ℚ)) : ℝ) * p 131 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((461)/144 : ℝ) ≤ ((77)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 131 + ((((1 : ℚ)) : ℝ) * p 132 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((115)/36 : ℝ) ≤ ((461)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 132 + ((((1 : ℚ)) : ℝ) * p 133 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((51)/16 : ℝ) ≤ ((115)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 133 + ((((1 : ℚ)) : ℝ) * p 134 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((229)/72 : ℝ) ≤ ((51)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 134 + ((((1 : ℚ)) : ℝ) * p 135 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((457)/144 : ℝ) ≤ ((229)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 135 + ((((1 : ℚ)) : ℝ) * p 136 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((19)/6 : ℝ) ≤ ((457)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 136 + ((((1 : ℚ)) : ℝ) * p 137 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((455)/144 : ℝ) ≤ ((19)/6 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 137 + ((((1 : ℚ)) : ℝ) * p 138 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((227)/72 : ℝ) ≤ ((455)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 148 + ((((-1 : ℚ)) : ℝ) * p 149 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((443)/144 : ℝ) ((37)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 149 + ((((-1 : ℚ)) : ℝ) * p 150 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((221)/72 : ℝ) ((443)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 150 + ((((-1 : ℚ)) : ℝ) * p 151 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((49)/16 : ℝ) ((221)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 151 + ((((-1 : ℚ)) : ℝ) * p 152 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((55)/18 : ℝ) ((49)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 152 + ((((-1 : ℚ)) : ℝ) * p 153 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((439)/144 : ℝ) ((55)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 153 + ((((-1 : ℚ)) : ℝ) * p 154 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((73)/24 : ℝ) ((439)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 154 + ((((-1 : ℚ)) : ℝ) * p 155 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((437)/144 : ℝ) ((73)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 155 + ((((-1 : ℚ)) : ℝ) * p 156 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((109)/36 : ℝ) ((437)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 156 + ((((-1 : ℚ)) : ℝ) * p 157 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((145)/48 : ℝ) ((109)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 157 + ((((-1 : ℚ)) : ℝ) * p 158 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((217)/72 : ℝ) ((145)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 158 + ((((-1 : ℚ)) : ℝ) * p 159 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((433)/144 : ℝ) ((217)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 159 + ((((-1 : ℚ)) : ℝ) * p 160 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit (3 : ℝ) ((433)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 160 + ((((-1 : ℚ)) : ℝ) * p 161 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((431)/144 : ℝ) (3 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 161 + ((((-1 : ℚ)) : ℝ) * p 162 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((215)/72 : ℝ) ((431)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 162 + ((((-1 : ℚ)) : ℝ) * p 163 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((143)/48 : ℝ) ((215)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 163 + ((((-1 : ℚ)) : ℝ) * p 164 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((107)/36 : ℝ) ((143)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 164 + ((((-1 : ℚ)) : ℝ) * p 165 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((427)/144 : ℝ) ((107)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 165 + ((((-1 : ℚ)) : ℝ) * p 166 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((71)/24 : ℝ) ((427)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 166 + ((((-1 : ℚ)) : ℝ) * p 167 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((425)/144 : ℝ) ((71)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 167 + ((((-1 : ℚ)) : ℝ) * p 168 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((53)/18 : ℝ) ((425)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 168 + ((((-1 : ℚ)) : ℝ) * p 169 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((47)/16 : ℝ) ((53)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 169 + ((((-1 : ℚ)) : ℝ) * p 170 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((211)/72 : ℝ) ((47)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 170 + ((((-1 : ℚ)) : ℝ) * p 171 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((421)/144 : ℝ) ((211)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 171 + ((((-1 : ℚ)) : ℝ) * p 172 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((35)/12 : ℝ) ((421)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 172 + ((((-1 : ℚ)) : ℝ) * p 173 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((419)/144 : ℝ) ((35)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 173 + ((((-1 : ℚ)) : ℝ) * p 174 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((209)/72 : ℝ) ((419)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 174 + ((((-1 : ℚ)) : ℝ) * p 175 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/48 : ℝ) ((209)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 175 + ((((-1 : ℚ)) : ℝ) * p 176 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((26)/9 : ℝ) ((139)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 176 + ((((-1 : ℚ)) : ℝ) * p 177 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((415)/144 : ℝ) ((26)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 177 + ((((-1 : ℚ)) : ℝ) * p 178 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/8 : ℝ) ((415)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 178 + ((((-1 : ℚ)) : ℝ) * p 179 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((413)/144 : ℝ) ((23)/8 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 179 + ((((-1 : ℚ)) : ℝ) * p 180 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((103)/36 : ℝ) ((413)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 261 + ((((-1 : ℚ)) : ℝ) * p 262 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((55)/24 : ℝ)) (t := ((331)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 262 + ((((-1 : ℚ)) : ℝ) * p 263 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((329)/144 : ℝ)) (t := ((55)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 263 + ((((-1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((41)/18 : ℝ)) (t := ((329)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 264 + ((((-1 : ℚ)) : ℝ) * p 265 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((109)/48 : ℝ)) (t := ((41)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 265 + ((((-1 : ℚ)) : ℝ) * p 266 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((163)/72 : ℝ)) (t := ((109)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 266 + ((((-1 : ℚ)) : ℝ) * p 267 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((325)/144 : ℝ)) (t := ((163)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 267 + ((((-1 : ℚ)) : ℝ) * p 268 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((9)/4 : ℝ)) (t := ((325)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 268 + ((((-1 : ℚ)) : ℝ) * p 269 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((323)/144 : ℝ)) (t := ((9)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 269 + ((((-1 : ℚ)) : ℝ) * p 270 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((161)/72 : ℝ)) (t := ((323)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 271 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((107)/48 : ℝ)) (t := ((161)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 271 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((20)/9 : ℝ)) (t := ((107)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 272 + ((((-1 : ℚ)) : ℝ) * p 273 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((319)/144 : ℝ)) (t := ((20)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 273 + ((((-1 : ℚ)) : ℝ) * p 274 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((53)/24 : ℝ)) (t := ((319)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 274 + ((((-1 : ℚ)) : ℝ) * p 275 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((317)/144 : ℝ)) (t := ((53)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 275 + ((((-1 : ℚ)) : ℝ) * p 276 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((79)/36 : ℝ)) (t := ((317)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 276 + ((((-1 : ℚ)) : ℝ) * p 277 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((35)/16 : ℝ)) (t := ((79)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 278 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((157)/72 : ℝ)) (t := ((35)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 278 + ((((-1 : ℚ)) : ℝ) * p 279 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((157)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 279 + ((((-1 : ℚ)) : ℝ) * p 280 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((13)/6 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 280 + ((((-1 : ℚ)) : ℝ) * p 281 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((311)/144 : ℝ)) (t := ((13)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 281 + ((((-1 : ℚ)) : ℝ) * p 282 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((155)/72 : ℝ)) (t := ((311)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 282 + ((((-1 : ℚ)) : ℝ) * p 283 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((103)/48 : ℝ)) (t := ((155)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 283 + ((((-1 : ℚ)) : ℝ) * p 284 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((103)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 285 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((307)/144 : ℝ)) (t := ((77)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 285 + ((((-1 : ℚ)) : ℝ) * p 286 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((17)/8 : ℝ)) (t := ((307)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 286 + ((((-1 : ℚ)) : ℝ) * p 287 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((305)/144 : ℝ)) (t := ((17)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 287 + ((((-1 : ℚ)) : ℝ) * p 288 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((19)/9 : ℝ)) (t := ((305)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 315 + ((((-1 : ℚ)) : ℝ) * p 316 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/12 : ℝ) ((277)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 316 + ((((-1 : ℚ)) : ℝ) * p 317 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/144 : ℝ) ((23)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 317 + ((((-1 : ℚ)) : ℝ) * p 318 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/72 : ℝ) ((275)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 318 + ((((-1 : ℚ)) : ℝ) * p 319 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((91)/48 : ℝ) ((137)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 319 + ((((-1 : ℚ)) : ℝ) * p 320 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((17)/9 : ℝ) ((91)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 320 + ((((-1 : ℚ)) : ℝ) * p 321 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((271)/144 : ℝ) ((17)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 321 + ((((-1 : ℚ)) : ℝ) * p 322 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((15)/8 : ℝ) ((271)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 408 + ((((1 : ℚ)) : ℝ) * p 409 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((61)/48 : ℝ) ≤ ((23)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 408 + (0) ≤ ((((281)/2970 : ℚ)) : ℝ)
      have hyp := sP.small ((23)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 409 + ((((1 : ℚ)) : ℝ) * p 410 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((91)/72 : ℝ) ≤ ((61)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 410 + ((((1 : ℚ)) : ℝ) * p 411 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((181)/144 : ℝ) ≤ ((91)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 411 + ((((1 : ℚ)) : ℝ) * p 412 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((5)/4 : ℝ) ≤ ((181)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 412 + ((((1 : ℚ)) : ℝ) * p 413 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((179)/144 : ℝ) ≤ ((5)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 413 + ((((1 : ℚ)) : ℝ) * p 414 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((89)/72 : ℝ) ≤ ((179)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 414 + ((((1 : ℚ)) : ℝ) * p 415 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/48 : ℝ) ≤ ((89)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 415 + ((((1 : ℚ)) : ℝ) * p 416 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((11)/9 : ℝ) ≤ ((59)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 416 + ((((1 : ℚ)) : ℝ) * p 417 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((175)/144 : ℝ) ≤ ((11)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 417 + ((((1 : ℚ)) : ℝ) * p 418 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((29)/24 : ℝ) ≤ ((175)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 418 + ((((1 : ℚ)) : ℝ) * p 419 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((173)/144 : ℝ) ≤ ((29)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 419 + ((((1 : ℚ)) : ℝ) * p 420 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((43)/36 : ℝ) ≤ ((173)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 420 + ((((1 : ℚ)) : ℝ) * p 421 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((19)/16 : ℝ) ≤ ((43)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 421 + ((((1 : ℚ)) : ℝ) * p 422 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((85)/72 : ℝ) ≤ ((19)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 422 + ((((1 : ℚ)) : ℝ) * p 423 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((169)/144 : ℝ) ≤ ((85)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 423 + ((((1 : ℚ)) : ℝ) * p 424 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((7)/6 : ℝ) ≤ ((169)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 424 + ((((1 : ℚ)) : ℝ) * p 425 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((167)/144 : ℝ) ≤ ((7)/6 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 425 + ((((1 : ℚ)) : ℝ) * p 426 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((83)/72 : ℝ) ≤ ((167)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 426 + ((((1 : ℚ)) : ℝ) * p 427 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((55)/48 : ℝ) ≤ ((83)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 427 + ((((1 : ℚ)) : ℝ) * p 428 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/36 : ℝ) ≤ ((55)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 428 + ((((1 : ℚ)) : ℝ) * p 429 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((163)/144 : ℝ) ≤ ((41)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 429 + ((((-1 : ℚ)) : ℝ) * p 430 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((9)/8 : ℝ) ((163)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 430 + ((((-1 : ℚ)) : ℝ) * p 431 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((161)/144 : ℝ) ((9)/8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 431 + ((((-1 : ℚ)) : ℝ) * p 432 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((10)/9 : ℝ) ((161)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 432 + ((((-1 : ℚ)) : ℝ) * p 433 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((53)/48 : ℝ) ((10)/9 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 433 + ((((-1 : ℚ)) : ℝ) * p 434 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((79)/72 : ℝ) ((53)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 434 + ((((-1 : ℚ)) : ℝ) * p 435 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((157)/144 : ℝ) ((79)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 435 + ((((-1 : ℚ)) : ℝ) * p 436 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((13)/12 : ℝ) ((157)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 436 + ((((-1 : ℚ)) : ℝ) * p 437 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((155)/144 : ℝ) ((13)/12 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 437 + ((((-1 : ℚ)) : ℝ) * p 438 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((77)/72 : ℝ) ((155)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 438 + ((((-1 : ℚ)) : ℝ) * p 439 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((17)/16 : ℝ) ((77)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 439 + ((((-1 : ℚ)) : ℝ) * p 440 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((19)/18 : ℝ) ((17)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 440 + ((((-1 : ℚ)) : ℝ) * p 441 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((151)/144 : ℝ) ((19)/18 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 441 + ((((-1 : ℚ)) : ℝ) * p 442 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((25)/24 : ℝ) ((151)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 442 + ((((-1 : ℚ)) : ℝ) * p 443 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((149)/144 : ℝ) ((25)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 294 + ((((1 : ℚ)) : ℝ) * p 322 + ((((1 : ℚ)) : ℝ) * p 408 + ((((1 : ℚ)) : ℝ) * p 443 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.growth 1 (t := ((149)/144 : ℝ)) (u := ((23)/18 : ℝ)) (L := ((15)/8 : ℝ)) (U := ((149)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 45 + ((((2 : ℚ)) : ℝ) * p 126 + ((((-1 : ℚ)) : ℝ) * p 180 + ((((-2 : ℚ)) : ℝ) * p 261 + (0)))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((547)/144 : ℝ), ((233)/72 : ℝ), ((233)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 148 + ((((1 : ℚ)) : ℝ) * p 168 + ((((1 : ℚ)) : ℝ) * p 171 + ((((-1 : ℚ)) : ℝ) * p 316 + ((((-1 : ℚ)) : ℝ) * p 319 + (0)))))) ≤ ((((149)/144 : ℚ)) : ℝ)
      have hL : ((37)/36 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((149)/144 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((53)/18 : ℝ), ((421)/144 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 34 + ((((1 : ℚ)) : ℝ) * p 104 + ((((-1 : ℚ)) : ℝ) * p 128 + (0)))) ≤ ((((13)/72 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 2 (lo := ((31)/8 : ℝ)) (hi := ((73)/18 : ℝ)) (u := ((29)/9 : ℝ)) (v := ((61)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 135 + ((((-1 : ℚ)) : ℝ) * p 138 + ((((1 : ℚ)) : ℝ) * p 294 + ((((-1 : ℚ)) : ℝ) * p 429 + (0)))))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((589)/144 : ℝ), ((149)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 133 + ((((1 : ℚ)) : ℝ) * p 180 + ((((-1 : ℚ)) : ℝ) * p 268 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 315 + ((((-2 : ℚ)) : ℝ) * p 423 + (0)))))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((51)/16 : ℝ), ((103)/36 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 0 + ((((-2 : ℚ)) : ℝ) * p 148 + ((((1 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 432 + (0)))) ≤ ((((149)/144 : ℚ)) : ℝ)
      have hL : ((37)/36 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((149)/144 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((37)/9 : ℝ), ((77)/36 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]

  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

/-- Fully raw sparse-side upper bound at this authentic grid cell. -/
theorem eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Filter.Tendsto scale Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in Filter.atTop, (a k:ℝ)/scale k ∈ Set.Icc ((15)/16 : ℝ) ((17)/18 : ℝ) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc ((37)/36 : ℝ) ((149)/144 : ℝ))
    (hsparse : ∀ ζ : ℝ, 0<ζ → ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (centralEarlyCap scale a k)).card:ℝ)/scale k ≤ (281:ℝ)/2970+ζ)
    (hn : ∀ᶠ k in Filter.atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in Filter.atTop, d∣n k)
    (hamem : ∀ᶠ k in Filter.atTop, a k∈S k) (hmmem : ∀ᶠ k in Filter.atTop, m k∈S k)
    (hmin : ∀ᶠ k in Filter.atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in Filter.atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Filter.Tendsto (fun k => (n k:ℝ)/scale k) Filter.atTop (𝓝 (28/3))) :
    ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (⌊(37/9 : ℝ)*scale k⌋₊)).card:ℝ)/scale k < 1+ε :=
  @eventually_integer_upper_of_sparseBox S scale n a m ((15)/16 : ℝ) ((17)/18 : ℝ) ((37)/36 : ℝ) ((149)/144 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun F sP => (physical F sP).trans (by norm_num))
    hs ε hε hbox hsparse hn hdeep hamem hmmem hmin hmax hN

end JSP000299.Certificates.CentralSparseH144A135M148

#print axioms JSP000299.Certificates.CentralSparseH144A135M148.eventually_integer_upper
