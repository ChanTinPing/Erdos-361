import JSP000299.Certificates.SparseDual

/-!
# Reusable real prefix rules for the middle 37/84 subdivision

These lemmas isolate what arbitrary true moduli contribute, independently of
the exact grid or compressed column format. The eventual semigroup-to-limit
theorem has to establish `TrueAperyModulus` for actual selected moduli.
-/

namespace JSP000299.Certificates

def aperyMass (F : ℝ → ℝ) (b t : ℝ) : ℝ := F t - F (t - b)

structure TrueAperyModulus (F : ℝ → ℝ) (N b : ℝ) : Prop where
  positive : 0 < b
  monotone : Monotone (aperyMass F b)
  capacity : ∀ t, aperyMass F b t ≤ b
  targetWindow : ∀ ts : List ℝ, (∀ t ∈ ts, 0 ≤ t) → ts.sum ≤ N + b →
    (ts.map (aperyMass F b)).sum ≤ b

theorem aperyMass_modulus_mono {F : ℝ → ℝ} (hF : Monotone F)
    {l r : ℝ} (hlr : l ≤ r) (t : ℝ) :
    aperyMass F l t ≤ aperyMass F r t := by
  exact sub_le_sub_left (hF (sub_le_sub_left hlr t)) _

theorem uncertainModulus_mono {F : ℝ → ℝ} (hF : Monotone F)
    {N b l r s t : ℝ} (hb : TrueAperyModulus F N b) (hl : l ≤ b)
    (hr : b ≤ r) (hst : s ≤ t) :
    aperyMass F l s ≤ aperyMass F r t :=
  (aperyMass_modulus_mono hF hl _).trans
    ((hb.monotone hst).trans (aperyMass_modulus_mono hF hr _))

theorem uncertainModulus_capacity {F : ℝ → ℝ} (hF : Monotone F)
    {N b l r : ℝ} (hb : TrueAperyModulus F N b) (hl : l ≤ b)
    (hr : b ≤ r) (t : ℝ) :
    aperyMass F l t ≤ r :=
  (aperyMass_modulus_mono hF hl _).trans ((hb.capacity t).trans hr)

private theorem List.sum_map_le {α : Type*} (f g : α → ℝ) (h : ∀ x, f x ≤ g x)
    (l : List α) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (h x) ih

theorem uncertainModulus_window {F : ℝ → ℝ} (hF : Monotone F)
    {N b l r : ℝ} (hb : TrueAperyModulus F N b) (hl : l ≤ b)
    (hr : b ≤ r) (ts : List ℝ) (hn : ∀ t ∈ ts, 0 ≤ t) (hts : ts.sum ≤ N + l) :
    (ts.map (aperyMass F l)).sum ≤ r :=
  (List.sum_map_le _ _ (aperyMass_modulus_mono hF hl) ts).trans
    ((hb.targetWindow ts hn (hts.trans (by linarith only [hl]))).trans hr)

theorem uncertainModulus_translate {F : ℝ → ℝ} (hF : Monotone F)
    {N b l r s t : ℝ} (hb : TrueAperyModulus F N b) (hl : l ≤ b)
    (hr : b ≤ r) (hst : s ≤ t) :
    F (t - r) - F (s - l) ≤ F t - F s := by
  have hm := uncertainModulus_mono hF hb hl hr hst
  unfold aperyMass at hm
  linarith only [hm]

/-- Coordinate convention shared by all subdivisions; rationals are cast only
at the boundary. In particular index shifting matches the real displacement
of a (lower or upper) admissible modulus. -/
noncomputable def prefixAt (F : ℝ → ℝ) (C H : ℝ) (i : ℕ) : ℝ := F (C - i / H)

theorem prefixAt_shift (F : ℝ → ℝ) (C H : ℝ) (i j : ℕ) :
    prefixAt F C H (i+j) = F ((C-i/H)-j/H) := by
  unfold prefixAt
  push_cast
  rw [add_div, sub_add_eq_sub_sub]

end JSP000299.Certificates
