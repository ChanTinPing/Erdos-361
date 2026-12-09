import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega

open scoped Pointwise

namespace JSP000299

/-- The elementary integer overlap step behind Lev's exact interval theorem.
A missing value would put the two sets in disjoint parts of a single enclosing
interval. This lemma has no additive-growth premise beyond the stated sizes. -/
theorem mem_add_of_enclosing_card (U V : Finset ℤ) (L M g : ℤ)
    (hL : 0 ≤ L) (hU : U ⊆ Finset.Icc 0 L) (hV : V ⊆ Finset.Icc 0 M)
    (hbig : max L g - min 0 (g - M) + 1 < (U.card : ℤ) + (V.card : ℤ)) :
    g ∈ U + V := by
  classical
  by_contra! hnot
  let W := V.image (fun y : ℤ => g - y)
  have hWcard : W.card = V.card :=
    Finset.card_image_of_injective V (by intro x y h; change g - x = g - y at h; omega)
  have hdis : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxW
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hxW
    change g - y = x at heq
    exact hnot (Finset.mem_add.mpr ⟨x, hxU, y, hy, by omega⟩)
  have hlo0 := min_le_left (0 : ℤ) (g - M)
  have hloM := min_le_right (0 : ℤ) (g - M)
  have hhiL := le_max_left L g
  have hhig := le_max_right L g
  have hsub : U ∪ W ⊆ Finset.Icc (min 0 (g - M)) (max L g) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hx0, hxL⟩ := Finset.mem_Icc.mp (hU hx)
      exact Finset.mem_Icc.mpr ⟨hlo0.trans hx0, hxL.trans hhiL⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy0, hyM⟩ := Finset.mem_Icc.mp (hV hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hWcard] at hcard
  have hcast : (U.card : ℤ) + (V.card : ℤ) ≤
      ((Finset.Icc (min 0 (g - M)) (max L g)).card : ℤ) := by exact_mod_cast hcard
  rw [Int.card_Icc_of_le (min 0 (g - M)) (max L g) (by omega)] at hcast
  omega

/-- An explicit central interval from summed cardinalities of two bounded sets.
With `U=κA` and `V=κA` or `(κ+1)A`, this is Lev 1997's two base enclosures
once Lev 1996's quantitative growth has supplied their cardinalities. -/
theorem central_interval_of_card_sum (U V : Finset ℤ) (L M b : ℤ)
    (hL : 0 ≤ L) (hU : U ⊆ Finset.Icc 0 L) (hV : V ⊆ Finset.Icc 0 M)
    (hsize : b ≤ (U.card : ℤ) + (V.card : ℤ)) (hspan : max L M + 1 < b) :
    Finset.Icc (L + M - b + 2) (b - 2) ⊆ U + V := by
  intro g hg
  obtain ⟨hgl, hgu⟩ := Finset.mem_Icc.mp hg
  apply mem_add_of_enclosing_card U V L M g hL hU hV
  have h₁ := le_max_left L M
  have h₂ := le_max_right L M
  rcases le_total L g with hLg | hgL <;>
    rcases le_total 0 (g - M) with h0 | h0
  · rw [max_eq_right hLg, min_eq_left h0]; omega
  · rw [max_eq_right hLg, min_eq_right h0]; omega
  · rw [max_eq_left hgL, min_eq_left h0]; omega
  · rw [max_eq_left hgL, min_eq_right h0]; omega

/-- Once an integer interval has span at least `d-1`, adjoining the choices
0 and `d` extends its right endpoint by `d` without opening a gap. -/
theorem interval_extend_by_endpoints (A B : Finset ℤ) (l u d : ℤ)
    (h0 : 0 ∈ A) (hd : d ∈ A) (_hd0 : 0 ≤ d) (hspan : d ≤ u - l + 1)
    (hI : Finset.Icc l u ⊆ B) :
    Finset.Icc l (u + d) ⊆ A + B := by
  intro x hx
  obtain ⟨hxl, hxu⟩ := Finset.mem_Icc.mp hx
  by_cases h : x ≤ u
  · exact Finset.mem_add.mpr ⟨0, h0, x, hI (Finset.mem_Icc.mpr ⟨hxl, h⟩), zero_add x⟩
  · exact Finset.mem_add.mpr ⟨d, hd, x - d, hI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by omega⟩

end JSP000299
