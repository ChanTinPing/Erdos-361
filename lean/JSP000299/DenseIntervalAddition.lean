import JSP000299.LevSemigroup

open scoped Classical
namespace JSP000299

/-- Adding a section with at most d holes to a complete interval of
span ≥d fills the whole Minkowski sum of the enclosing intervals.
Both endpoints of the section are required to be actual selected points. -/
theorem add_complete_interval_of_hole_bound
    (S : AddSubmonoid ℕ) (Q : Finset ℕ) {a b u v d : ℕ}
    (ha : a∈Q) (hb : b∈Q) (hQ : Q⊆Finset.Icc a b)
    (hmem : ∀ q∈Q, q∈S) (hI : ∀ x∈Finset.Icc u v, x∈S)
    (hholes : ((Finset.Icc a b)\Q).card≤d) (hspan : d≤v-u) (huv : u≤v)
    {z : ℕ} (hz : z∈Finset.Icc (u+a) (v+b)) :
    z∈S := by
  obtain ⟨hzlo,hzhi⟩ := Finset.mem_Icc.mp hz
  let c := z-u
  have hc : a≤c := by dsimp only [c]; omega
  by_cases hcb : b≤c
  · have hzb : z-b∈Finset.Icc u v := by
      apply Finset.mem_Icc.mpr
      dsimp only [c] at hcb
      omega
    have he : b+(z-b)=z := by dsimp only [c] at hcb; omega
    exact he ▸ S.add_mem (hmem b hb) (hI _ hzb)
  let L := Q.filter (·≤c)
  have hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hc⟩⟩
  let q := L.max' hL
  have hqm : q∈L := Finset.max'_mem _ _
  have hq := Finset.mem_filter.mp hqm
  have hqa : a≤q := (Finset.mem_Icc.mp (hQ hq.1)).1
  have hcut : Finset.Ioc q c⊆(Finset.Icc a b)\Q := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hx
    apply Finset.mem_sdiff.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨hqa.trans hlo.le,hhi.trans (le_of_not_ge hcb)⟩
    · intro h
      have H := Finset.le_max' L x (Finset.mem_filter.mpr ⟨h,hhi⟩)
      exact not_lt_of_ge H hlo
  have hqc : c-q≤d := by
    have H := (Finset.card_le_card hcut).trans hholes
    rwa [Nat.card_Ioc] at H
  have hZ := hq.2
  dsimp only [c] at hZ hqc
  have hZq : z-q∈Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he : q+(z-q)=z := by omega
  exact he ▸ S.add_mem (hmem q hq.1) (hI _ hZq)

/-- Width-only formulation of the preceding inclusion, expressed using
the actual size and true integer span. -/
theorem add_complete_interval_of_size
    (S : AddSubmonoid ℕ) (Q : Finset ℕ) {a b u v : ℕ}
    (ha : a∈Q) (hb : b∈Q) (hQ : Q⊆Finset.Icc a b)
    (hmem : ∀ q∈Q, q∈S) (hI : ∀ x∈Finset.Icc u v, x∈S)
    (hsize : b+1-a≤Q.card+(v-u)) (huv : u≤v)
    {z : ℕ} (hz : z∈Finset.Icc (u+a) (v+b)) :
    z∈S := by
  apply add_complete_interval_of_hole_bound S Q ha hb hQ hmem hI (d:=v-u) _ le_rfl huv hz
  rw [Finset.card_sdiff_of_subset hQ,Nat.card_Icc]
  omega

end JSP000299
