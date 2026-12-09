import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic

namespace JSP000299.Certificates.CentralDense

/-- A convenient discrete formulation of a bound on consecutive gaps:
from any integer in the span one can step backward to a selected anchor. -/
def BackwardGap (T : Finset ℕ) (a b d : ℕ) : Prop :=
  ∀ z, a≤z → z≤b → ∃ y∈T, y≤z ∧ z≤y+d

/-- Two not necessarily equal finite interval slices with few missing
elements form a full trimmed interval in their sumset. The trim is the
sum of the actual numbers of missing integer positions, not a density
guess. Repeated summands are allowed when the sets coincide. -/
theorem pair_mem_of_holes (P Q : Finset ℕ) {a b c d z : ℕ}
    (hP : P⊆Finset.Icc a b) (hQ : Q⊆Finset.Icc c d)
    (hBa : a≤b) (hDc : c≤d)
    (hmin : (Finset.Icc a b \ P).card+(Finset.Icc c d \ Q).card ≤ min (b-a) (d-c))
    (hlo : a+c+(Finset.Icc a b \ P).card+(Finset.Icc c d \ Q).card≤z)
    (hhi : z+(Finset.Icc a b \ P).card+(Finset.Icc c d \ Q).card≤b+d) :
    ∃ x∈P, ∃ y∈Q, x+y=z := by
  classical
  let H := (Finset.Icc a b \ P).card+(Finset.Icc c d \ Q).card
  let U := min b (z-c)
  let L := max a (z-d)
  let I := Finset.Icc L U
  have hzC : c≤z := by omega
  have hH : H≤min (b-a) (d-c) := hmin
  have hLo : a+c+H≤z := by dsimp only [H]; omega
  have hHi : z+H≤b+d := by dsimp only [H]; omega
  have hLU : L+H≤U := by
    dsimp only [L,U]
    rw [le_min_iff]
    rcases le_total a (z-d) with h|h
    · rw [max_eq_right h]
      constructor
      · omega
      · have h' := min_le_right (b-a) (d-c)
        omega
    · rw [max_eq_left h]
      constructor
      · have h' := min_le_left (b-a) (d-c)
        omega
      · omega
  have hcard : H<I.card := by
    show H<(Finset.Icc L U).card
    rw [Nat.card_Icc]
    omega
  have hCoords (x : ℕ) (hx : x∈I) : x∈Finset.Icc a b ∧ z-x∈Finset.Icc c d ∧ x≤z := by
    obtain ⟨hxL,hxU⟩ := Finset.mem_Icc.mp hx
    have h1 : a≤L := le_max_left _ _
    have h2 : z-d≤L := le_max_right _ _
    have h3 : U≤b := min_le_left _ _
    have h4 : U≤z-c := min_le_right _ _
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  let X := I.filter (·∉P)
  let Y := I.filter (fun x => z-x∉Q)
  have hX : X.card≤(Finset.Icc a b \ P).card :=
    Finset.card_le_card (by
      intro x hx
      obtain ⟨hxI,hxp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨(hCoords x hxI).1,hxp⟩)
  have hY : Y.card≤(Finset.Icc c d \ Q).card := by
    have hImg : Y.image (fun x => z-x) ⊆ Finset.Icc c d \ Q := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxI,hxQ⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨(hCoords x hxI).2.1,hxQ⟩
    have hInj : Set.InjOn (fun x : ℕ => z-x) ↑Y := by
      intro x hx y hy h
      have hxz := (hCoords x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2.2
      have hyz := (hCoords y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).2.2
      change z-x=z-y at h
      omega
    rw [←Finset.card_image_of_injOn hInj]
    exact Finset.card_le_card hImg
  by_contra! hnone
  have hsub : I⊆X∪Y := by
    intro x hx
    by_cases hxp : x∈P
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hx,?_⟩
      intro hq
      have hxz := (hCoords x hx).2.2
      exact hnone x hxp (z-x) hq (by omega)
    · exact Finset.mem_union_left Y (Finset.mem_filter.mpr ⟨hx,hxp⟩)
  have HC := (Finset.card_le_card hsub).trans (Finset.card_union_le X Y)
  dsimp only [H] at hcard
  omega

/-- Translates of an integer seed interval by genuine selected elements
cover the entire endpoint sum as soon as the seed bridges the maximum
discrete backward gap. This formulation works inside any additive
submonoid, preserving actual rather than nominal anchors. -/
theorem extend_true_seed (S : AddSubmonoid ℕ) (T : Finset ℕ)
    {L U a b d : ℕ} (hseed : ∀ z, L≤z → z≤U → z∈S)
    (hT : ∀ t∈T, t∈S) (hb : b∈T) (hgap : BackwardGap T a b d)
    (hseedWidth : L+d≤U) :
    ∀ z, L+a≤z → z≤U+b → z∈S := by
  intro z hzL hzU
  by_cases hz : z-L≤b
  · obtain ⟨y,hy,hyl,hyu⟩ := hgap (z-L) (by omega) hz
    have hh : z-y∈S := hseed (z-y) (by omega) (by omega)
    have he : y+(z-y)=z := by omega
    exact he ▸ S.add_mem (hT y hy) hh
  · have hh : z-b∈S := hseed (z-b) (by omega) (by omega)
    have he : b+(z-b)=z := by omega
    exact he ▸ S.add_mem (hT b hb) hh

end JSP000299.Certificates.CentralDense
