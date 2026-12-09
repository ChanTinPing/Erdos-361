import JSP000299.Certificates.FastSparse

/-!
True central layer-four grid box `(a,m,H)=(130,148,144)`
(`baseline`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralBase0

def originalIndex : Fin 62 → ℕ := ![0, 1, 2, 3, 4, 134, 263, 264, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443]

def cert : SparseDual 62 62 where
  rows := ![
    [(0, 1), (1, (-1))], -- L38: unit-step density capacity
    [(1, 1), (2, (-1))], -- L38: unit-step density capacity
    [(2, 1), (3, (-1))], -- L38: unit-step density capacity
    [(3, 1), (4, (-1))], -- L38: unit-step density capacity
    [(6, (-1)), (7, 1)], -- L37: prefix monotonicity, L41: one-step true-modulus Apéry monotonicity
    [(8, 1), (9, (-1))], -- L38: unit-step density capacity
    [(9, 1), (10, (-1))], -- L38: unit-step density capacity
    [(10, 1), (11, (-1))], -- L38: unit-step density capacity
    [(11, 1), (12, (-1))], -- L46: earliest-prefix maximum gap
    [(12, 1), (13, (-1))], -- L46: earliest-prefix maximum gap
    [(13, 1), (14, (-1))], -- L46: earliest-prefix maximum gap
    [(14, 1), (15, (-1))], -- L46: earliest-prefix maximum gap
    [(15, 1), (16, (-1))], -- L46: earliest-prefix maximum gap
    [(16, 1), (17, (-1))], -- L46: earliest-prefix maximum gap
    [(17, 1), (18, (-1))], -- L46: earliest-prefix maximum gap
    [(18, 1), (19, (-1))], -- L46: earliest-prefix maximum gap
    [(19, 1), (20, (-1))], -- L46: earliest-prefix maximum gap
    [(20, 1), (21, (-1))], -- L46: earliest-prefix maximum gap
    [(21, 1), (22, (-1))], -- L46: earliest-prefix maximum gap
    [(22, 1), (23, (-1))], -- L46: earliest-prefix maximum gap
    [(23, 1), (24, (-1))], -- L46: earliest-prefix maximum gap
    [(24, 1), (25, (-1))], -- L46: earliest-prefix maximum gap
    [(25, 1), (26, (-1))], -- L46: earliest-prefix maximum gap
    [(26, 1), (27, (-1))], -- L46: earliest-prefix maximum gap
    [(27, 1), (28, (-1))], -- L46: earliest-prefix maximum gap
    [(28, 1), (29, (-1))], -- L46: earliest-prefix maximum gap
    [(29, 1), (30, (-1))], -- L46: earliest-prefix maximum gap
    [(30, 1), (31, (-1))], -- L46: earliest-prefix maximum gap
    [(31, 1), (32, (-1))], -- L46: earliest-prefix maximum gap
    [(32, 1), (33, (-1))], -- L46: earliest-prefix maximum gap
    [(33, 1), (34, (-1))], -- L46: earliest-prefix maximum gap
    [(34, 1), (35, (-1))], -- L46: earliest-prefix maximum gap
    [(35, 1), (36, (-1))], -- L46: earliest-prefix maximum gap
    [(36, 1), (37, (-1))], -- L46: earliest-prefix maximum gap
    [(37, 1), (38, (-1))], -- L46: earliest-prefix maximum gap
    [(38, 1), (39, (-1))], -- L46: earliest-prefix maximum gap
    [(39, 1), (40, (-1))], -- L46: earliest-prefix maximum gap
    [(40, 1), (41, (-1))], -- L46: earliest-prefix maximum gap
    [(41, 1), (42, (-1))], -- L46: earliest-prefix maximum gap
    [(42, 1), (43, (-1))], -- L46: earliest-prefix maximum gap
    [(43, 1), (44, (-1))], -- L46: earliest-prefix maximum gap
    [(44, 1), (45, (-1))], -- L46: earliest-prefix maximum gap
    [(45, 1), (46, (-1))], -- L46: earliest-prefix maximum gap
    [(46, 1), (47, (-1))], -- L46: earliest-prefix maximum gap
    [(47, 1), (48, (-1))], -- L46: earliest-prefix maximum gap
    [(48, 1), (49, (-1))], -- L46: earliest-prefix maximum gap
    [(49, 1), (50, (-1))], -- L46: earliest-prefix maximum gap
    [(50, 1), (51, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(51, 1), (52, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(52, 1), (53, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(53, 1), (54, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(54, 1), (55, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(55, 1), (56, (-1))], -- L46: earliest-prefix maximum gap, L50: missing actual-modulus gap
    [(56, 1), (57, (-1))], -- L46: earliest-prefix maximum gap
    [(57, 1), (58, (-1))], -- L46: earliest-prefix maximum gap
    [(58, 1), (59, (-1))], -- L46: earliest-prefix maximum gap
    [(59, 1), (60, (-1))], -- L46: earliest-prefix maximum gap
    [(60, 1), (61, (-1))], -- L46: earliest-prefix maximum gap
    [(8, (-1))], -- L52: earliest mass lower bound
    [(6, 4), (11, (-4)), (61, 1)], -- L100: true-modulus target window tuple
    [(4, 2), (5, (-2)), (61, 2)], -- L100: true-modulus target window tuple
    [(5, 3), (7, (-3))] -- L100: true-modulus target window tuple
    ]
  rhs := ![(1/144), (1/144), (1/144), (1/144), 0, (1/144), (1/144), (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((-13)/144), (131/144), (131/144), (131/144)]
  weight := ![1, 1, 1, 1, 1, (1/4), (1/4), (1/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (5/4), (1/4), (1/4), (1/2), (1/3)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem verified : cert.asAffine.Verified ((1721/1728) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((1721/1728) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 62) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralBase0
