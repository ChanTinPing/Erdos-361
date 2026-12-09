import JSP000299.Certificates.CentralDenseCores
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace JSP000299.Certificates.CentralDense

/-- Pick the two smallest holes among a collection of slots. Slots
may index the same selected set more than once. Four occupied slots
are needed for the exact half-total bound. -/
theorem choose_two_smallest_holes {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (d : ι→ℕ) (hs : 4≤s.card) :
    ∃ i∈s, ∃ j∈s.erase i,
      (∀ x∈s, d i≤d x) ∧ (∀ x∈s.erase i, d j≤d x) ∧
        2*(d i+d j)≤∑ x∈s, d x := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s d (Finset.card_pos.mp (by omega))
  let R := s.erase i
  have hRc : R.card=s.card-1 := Finset.card_erase_of_mem hi
  obtain ⟨j,hj,hmin'⟩ := Finset.exists_min_image R d (Finset.card_pos.mp (by omega))
  let U := R.erase j
  have hUc : U.card=R.card-1 := Finset.card_erase_of_mem hj
  have hjS : j∈s := Finset.mem_of_mem_erase hj
  have hij : d i≤d j := hmin j hjS
  have htwo : 2≤U.card := by omega
  have hsum : 2*d j≤∑ x∈U,d x := by
    have hconst : (∑ _x∈U,d j)=U.card*d j := by
      simp only [Finset.sum_const,Nat.nsmul_eq_mul]
    calc
      2*d j ≤ U.card*d j := Nat.mul_le_mul_right (d j) htwo
      _ = ∑ _x∈U,d j := hconst.symm
      _ ≤ ∑ x∈U,d x := Finset.sum_le_sum (fun x hx => hmin' x (Finset.mem_of_mem_erase hx))
  have hiSum : d i+(∑ x∈R,d x) =∑ x∈s,d x := Finset.add_sum_erase s d hi
  have hjSum : d j+(∑ x∈U,d x) =∑ x∈R,d x := Finset.add_sum_erase R d hj
  exact ⟨i,hi,j,hj,hmin,hmin',by omega⟩

/-- If two cheap slots exist, the second-smallest hole is cheap even
when the index of the cheapest slot is determined noncanonically. -/
theorem second_hole_le_of_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι→ℕ)
    {i j u v : ι} {D : ℕ} (hu : u∈s) (hv : v∈s) (hne : u≠v)
    (hdu : d u≤D) (hdv : d v≤D) (hsecond : ∀ x∈s.erase i, d j≤d x) :
    d j≤D := by
  by_cases hui : u=i
  · exact (hsecond v (Finset.mem_erase.mpr ⟨by
      intro e
      exact hne (hui.trans e.symm),hv⟩)).trans hdv
  · exact (hsecond u (Finset.mem_erase.mpr ⟨hui,hu⟩)).trans hdu

/-- Translate a confirmed integer seed through every remaining slot.
Once the initial interval is long enough, further translations preserve
the width condition because the actual span of each slot is nonnegative. -/
theorem extend_seed_through_slots {ι : Type*} [DecidableEq ι]
    (S : AddSubmonoid ℕ) (s : Finset ι) (T : ι→Finset ℕ) (a b : ι→ℕ)
    {L U D : ℕ} (hseed : ∀ z, L≤z → z≤U → z∈S) (hw : L+D≤U)
    (hab : ∀ i, a i≤b i) (hb : ∀ i, b i∈T i)
    (hT : ∀ i z, z∈T i → z∈S)
    (hg : ∀ i, BackwardGap (T i) (a i) (b i) D) :
    ∀ z, L+(∑ i∈s,a i)≤z → z≤U+(∑ i∈s,b i) → z∈S := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,add_zero] using hseed
  | @insert i s hi ih =>
    have hsAB : (∑ i ∈ s,a i)≤∑ i∈s,b i := Finset.sum_le_sum (fun i _ => hab i)
    have hw' : L+(∑ i∈s,a i)+D≤U+(∑ i∈s,b i) := by omega
    have he := extend_true_seed S (T i) ih (hT i) (hb i) (hg i) hw'
    intro z hzl hzr
    rw [Finset.sum_insert hi] at hzl hzr
    exact he z (by omega) (by omega)

/-- A selected pair pays a single trim, then the remaining slots are
attached without any further loss. These are actual picks inside an
additive semigroup, not formal interval variables. -/
theorem mixed_slots_true_core {ι : Type*} [DecidableEq ι]
    (S : AddSubmonoid ℕ) (s : Finset ι) (T : ι→Finset ℕ) (a b : ι→ℕ)
    {i j : ι} (hi : i∈s) (hj : j∈s.erase i) {D : ℕ}
    (hab : ∀ k, a k≤b k) (hT : ∀ k z, z∈T k → z∈S)
    (hB : ∀ k, T k⊆Finset.Icc (a k) (b k)) (hb : ∀ k, b k∈T k)
    (hg : ∀ k, BackwardGap (T k) (a k) (b k) D)
    (hDense : physicalHoles (T i) (a i) (b i)+physicalHoles (T j) (a j) (b j)≤
      min (b i-a i) (b j-a j))
    (hWide : a i+a j+2*(physicalHoles (T i) (a i) (b i)+physicalHoles (T j) (a j) (b j))+D≤b i+b j) :
    let pay := physicalHoles (T i) (a i) (b i)+physicalHoles (T j) (a j) (b j)
    ∀ z, (∑ k∈s, a k)+pay≤z → z+pay≤∑ k∈s,b k → z∈S := by
  let pay := physicalHoles (T i) (a i) (b i)+physicalHoles (T j) (a j) (b j)
  let U := (s.erase i).erase j
  have hseed (z : ℕ) (hL : a i+a j+pay≤z) (hR : z≤b i+b j-pay) : z∈S := by
    have hR' : z+pay≤b i+b j := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := pair_mem_of_holes (T i) (T j)
      (hB i) (hB j) (hab i) (hab j) hDense
      (show a i+a j+(Finset.Icc (a i) (b i) \ T i).card+
        (Finset.Icc (a j) (b j) \ T j).card≤z by dsimp only [pay,physicalHoles] at hL; omega)
      (show z+(Finset.Icc (a i) (b i) \ T i).card+
        (Finset.Icc (a j) (b j) \ T j).card≤b i+b j by dsimp only [pay,physicalHoles] at hR'; omega)
    exact hxy ▸ S.add_mem (hT i x hx) (hT j y hy)
  have hw : a i+a j+pay+D≤b i+b j-pay := by
    change a i+a j+2*pay+D≤b i+b j at hWide
    omega
  have hfold := extend_seed_through_slots S U T a b hseed hw hab hb hT hg
  have hsum (f : ι→ℕ) : f i+f j+(∑ k∈U,f k)=∑ k∈s,f k := by
    have H := Finset.add_sum_erase (s.erase i) f hj
    rw [add_assoc,H,Finset.add_sum_erase s f hi]
  change ∀ z : ℕ, (∑ k∈s, a k)+pay≤z → z+pay≤(∑ k∈s, b k) → z∈S
  intro z hzL hzH
  have hsa := hsum a
  have hsb := hsum b
  exact hfold z (by omega) (by omega)

end JSP000299.Certificates.CentralDense
