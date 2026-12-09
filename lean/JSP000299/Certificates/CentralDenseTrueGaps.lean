import JSP000299.Certificates.CentralDenseActualFour
import Mathlib.Data.Finset.Max

namespace JSP000299.Certificates.CentralDense

/-- A finite occupied span has a bounded backward gap even without
an additive core: any empty run already costs that many true holes. -/
theorem backwardGap_of_physicalHoles
    (P : Finset ℕ) {a b : ℕ} (ha : a∈P) :
    BackwardGap P a b (physicalHoles P a b) := by
  classical
  intro x hax hxb
  let W := P.filter (·≤x)
  have haW : a∈W := Finset.mem_filter.mpr ⟨ha,hax⟩
  let y := W.max' ⟨a,haW⟩
  have hyW : y∈W := Finset.max'_mem W _
  have hyP : y∈P := (Finset.mem_filter.mp hyW).1
  have hyx : y≤x := (Finset.mem_filter.mp hyW).2
  have hay : a≤y := Finset.le_max' W a haW
  have hs : Finset.Ioc y x ⊆ Finset.Icc a b \ P := by
    intro z hz
    obtain ⟨hyz,hzx⟩ := Finset.mem_Ioc.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hay.trans hyz.le,hzx.trans hxb⟩,?_⟩
    intro hzP
    have hzW : z∈W := Finset.mem_filter.mpr ⟨hzP,hzx⟩
    exact (not_le_of_gt hyz) (Finset.le_max' W z hzW)
  have hc := Finset.card_le_card hs
  change (Finset.Ioc y x).card≤physicalHoles P a b at hc
  rw [Nat.card_Ioc] at hc
  exact ⟨y,hyP,hyx,by omega⟩

/-- If genuine boxes have width/gap bound (D), a bounded backward
gap is monotone in (D). -/
theorem BackwardGap.widen {T : Finset ℕ} {a b d D : ℕ}
    (h : BackwardGap T a b d) (hg : d≤D) : BackwardGap T a b D := by
  intro x hx hy
  obtain ⟨y,hyT,hyx,hxu⟩ := h x hx hy
  exact ⟨y,hyT,hyx,by omega⟩

/-- Canonical actual min/max witnesses; nominal clipping endpoints are
not assumed to be in the selected band. -/
theorem true_span_of_nonempty (T : Finset ℕ) (h : T.Nonempty) :
    ∃ a∈T, ∃ b∈T, a≤b ∧ T⊆Finset.Icc a b := by
  let a := T.min' h
  let b := T.max' h
  have ha := Finset.min'_mem T h
  have hb := Finset.max'_mem T h
  refine ⟨a,ha,b,hb,Finset.min'_le T b hb,?_⟩
  intro x hx
  exact Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx,Finset.le_max' T x hx⟩

end JSP000299.Certificates.CentralDense
