/-
Portion of Mateo Matijasevick's Erdős #361 Lean development, MIT-licensed.
Original pinned revision: 27f45e7f84894993c1471e952608319aebc53eee.
The arbitrary-multiplicity core is Part 1 of Erdos361/Asymptotics.lean.
The small interface to iterated sumsets comes from Erdos361/Covering.lean.
Changes: import only the graph-independent-set/Roth dependency, and use a
local namespace to avoid loading unrelated inverse theorems.
See vendor/LICENSE-Matijasevick-MIT for the upstream license.
-/
import Erdos361.GoodCore
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Filter Topology
open scoped Pointwise Classical

namespace JSP000299.UpstreamRoth

def hfold (B : Finset ℕ) (h x : ℕ) : Prop :=
  ∃ f : Fin h → ℕ, (∀ i, f i ∈ B) ∧ (∑ i, f i) = x

/-- The empty sum: `0 ∈ 0·B`. -/
lemma hfold_zero (B : Finset ℕ) : hfold B 0 0 :=
  ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- Prepend one element `b ∈ B` to an `h`-fold representation. -/
lemma hfold_cons {B : Finset ℕ} {h x b : ℕ} (hb : b ∈ B) (hx : hfold B h x) :
    hfold B (h + 1) (b + x) := by
  obtain ⟨f, hf, hsum⟩ := hx
  refine ⟨Fin.cons b f, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hb
    · intro j; simpa using hf j
  · rw [Fin.sum_cons, hsum]

lemma hfold_add {B : Finset ℕ} {a b x y : ℕ} (Hx : hfold B a x) (Hy : hfold B b y) :
    hfold B (a + b) (x + y) := by
  obtain ⟨f, hf, hfs⟩ := Hx
  obtain ⟨g, hg, hgs⟩ := Hy
  refine ⟨Fin.append f g, ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [Fin.append_left]; exact hf j
    · rw [Fin.append_right]; exact hg j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hfs, hgs]


/-! ## Part 1. Good cores with an arbitrary multiplicity threshold -/

/-- Left ends `x < g` of three-term progressions `x, g, 2g - x` of `A` centred at `g`. -/
def apPairs (A : Finset ℕ) (g : ℕ) : Finset ℕ := A.filter (fun x => x < g ∧ 2 * g - x ∈ A)

/-- `G` is an `m`-good core of `A`: `G ⊆ A` and every `g ∈ G` is the midpoint of at least `m`
three-term progressions of `A`. -/
def GoodCoreM (A G : Finset ℕ) (m : ℕ) : Prop := G ⊆ A ∧ ∀ g ∈ G, m ≤ (apPairs A g).card

/-- A good element has a pair `{x, 2g - x} ⊆ A` avoiding any set `S` with `|S| < m`. -/
lemma goodcoreM_fresh_pair (A G : Finset ℕ) (m : ℕ) (hgood : GoodCoreM A G m) {g : ℕ}
    (hg : g ∈ G) (S : Finset ℕ) (hS : S.card + 1 ≤ m) :
    ∃ x, x ∈ A ∧ (2 * g - x) ∈ A ∧ x < g ∧ x ∉ S ∧ (2 * g - x) ∉ S := by
  set P : Finset ℕ := apPairs A g with hP
  have hPcard : m ≤ P.card := hgood.2 g hg
  have hmem : ∀ x ∈ P, x ∈ A ∧ x < g ∧ 2 * g - x ∈ A := by
    intro x hx
    rw [hP, apPairs, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  set Bl : Finset ℕ := P.filter (fun x => x ∈ S ∨ 2 * g - x ∈ S) with hBl
  have hBlcard : Bl.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun x => if x ∈ S then x else 2 * g - x)
    · intro x hx
      simp only [Finset.mem_coe, hBl, Finset.mem_filter] at hx
      by_cases hxS : x ∈ S
      · simpa [hxS] using hxS
      · rcases hx.2 with h | h
        · exact absurd h hxS
        · simpa [hxS] using h
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, hBl, Finset.mem_filter] at hx₁ hx₂
      have hlt₁ := (hmem x₁ hx₁.1).2.1
      have hlt₂ := (hmem x₂ hx₂.1).2.1
      by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S <;> simp only [h1, h2, if_true, if_false] at heq <;> omega
  have hfree : (P \ Bl).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hfree
  rw [Finset.mem_sdiff] at hx
  obtain ⟨hxP, hxnBl⟩ := hx
  have hxm := hmem x hxP
  refine ⟨x, hxm.1, hxm.2.2, hxm.2.1, ?_, ?_⟩
  · intro hxS; exact hxnBl (by rw [hBl, Finset.mem_filter]; exact ⟨hxP, Or.inl hxS⟩)
  · intro hxS; exact hxnBl (by rw [hBl, Finset.mem_filter]; exact ⟨hxP, Or.inr hxS⟩)

/-- Multiset distinctification with threshold `m`: a multiset over `A` of size `≤ m` whose repeated
elements lie in an `m`-good core has the same sum and size as some `Nodup` multiset over `A`. -/
lemma goodcoreM_distinctify_ms (A G : Finset ℕ) (m : ℕ) (hgood : GoodCoreM A G m) :
    ∀ M : Multiset ℕ, M.card ≤ m → (∀ x ∈ M, x ∈ A) → (∀ x, 2 ≤ M.count x → x ∈ G) →
      ∃ N : Multiset ℕ, N.Nodup ∧ (∀ x ∈ N, x ∈ A) ∧ N.sum = M.sum ∧ N.card = M.card := by
  suffices H : ∀ e : ℕ, ∀ M : Multiset ℕ, M.card - M.toFinset.card ≤ e → M.card ≤ m →
      (∀ x ∈ M, x ∈ A) → (∀ x, 2 ≤ M.count x → x ∈ G) →
      ∃ N : Multiset ℕ, N.Nodup ∧ (∀ x ∈ N, x ∈ A) ∧ N.sum = M.sum ∧ N.card = M.card by
    intro M h1 h2 h3; exact H _ M le_rfl h1 h2 h3
  intro e
  induction e with
  | zero =>
    intro M he hcard hA hrep
    have hnd : M.Nodup := by
      have h1 := Multiset.toFinset_card_le M
      have hcd : M.toFinset.card = M.dedup.card := rfl
      have hded : M.dedup = M :=
        Multiset.eq_of_le_of_card_le (Multiset.dedup_le M) (by omega)
      exact (Multiset.dedup_eq_self).mp hded
    exact ⟨M, hnd, hA, rfl, rfl⟩
  | succ e ih =>
    intro M he hcard hA hrep
    by_cases hnd : M.Nodup
    · exact ⟨M, hnd, hA, rfl, rfl⟩
    · rw [Multiset.nodup_iff_count_le_one] at hnd
      push_neg at hnd
      obtain ⟨g, hgc⟩ := hnd
      have hg2 : 2 ≤ M.count g := by omega
      have hgG : g ∈ G := hrep g hg2
      have hgM : g ∈ M := Multiset.count_pos.mp (by omega)
      have hg_in_e : g ∈ M.erase g := by
        rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
      set M0 : Multiset ℕ := (M.erase g).erase g with hM0
      have hMeq : M = g ::ₘ g ::ₘ M0 := by
        rw [hM0, Multiset.cons_erase hg_in_e, Multiset.cons_erase hgM]
      have hM0le : M0 ≤ M := (Multiset.erase_le _ _).trans (Multiset.erase_le _ _)
      have hM0card : M0.card + 2 = M.card := by
        rw [hMeq]; simp only [Multiset.card_cons]
      have hScard : M0.toFinset.card + 1 ≤ m := by
        have h1 := Multiset.toFinset_card_le M0
        omega
      obtain ⟨x, hxA, hyA, hxg, hxS, hyS⟩ :=
        goodcoreM_fresh_pair A G m hgood hgG M0.toFinset hScard
      set y : ℕ := 2 * g - x with hy
      have hxM0 : x ∉ M0 := fun h => hxS (Multiset.mem_toFinset.mpr h)
      have hyM0 : y ∉ M0 := fun h => hyS (Multiset.mem_toFinset.mpr h)
      have hxney : x ≠ y := by rw [hy]; omega
      set M' : Multiset ℕ := x ::ₘ y ::ₘ M0 with hM'
      have hM'card : M'.card = M.card := by
        rw [hM', Multiset.card_cons, Multiset.card_cons]; omega
      have hxy : x + y = 2 * g := by rw [hy]; omega
      have hM'sum : M'.sum = M.sum := by
        rw [hM', hMeq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
          Multiset.sum_cons]; omega
      have hcx0 : M0.count x = 0 := Multiset.count_eq_zero.mpr hxM0
      have hcy0 : M0.count y = 0 := Multiset.count_eq_zero.mpr hyM0
      have hM'A : ∀ z ∈ M', z ∈ A := by
        intro z hz
        rw [hM', Multiset.mem_cons, Multiset.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact hxA
        · exact hyA
        · exact hA z (Multiset.mem_of_le hM0le hz)
      have hM'rep : ∀ z, 2 ≤ M'.count z → z ∈ G := by
        intro z hz2
        have hcount : M'.count z =
            M0.count z + (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
          rw [hM', Multiset.count_cons, Multiset.count_cons]; ring
        rw [hcount] at hz2
        have hle : M0.count z ≤ M.count z := Multiset.count_le_of_le z hM0le
        by_cases hzx : z = x
        · have hzny : ¬ z = y := fun h => hxney (by rw [← hzx]; exact h)
          rw [if_pos hzx, if_neg hzny, hzx, hcx0] at hz2; omega
        · by_cases hzy : z = y
          · rw [if_neg hzx, if_pos hzy, hzy, hcy0] at hz2; omega
          · rw [if_neg hzx, if_neg hzy] at hz2
            exact hrep z (by omega)
      have hMtf : M.toFinset.card ≤ M0.toFinset.card + 1 := by
        rw [hMeq, Multiset.toFinset_cons, Multiset.toFinset_cons, Finset.insert_idem]
        exact Finset.card_insert_le _ _
      have hxni : x ∉ insert y M0.toFinset := by
        rw [Finset.mem_insert]; push_neg; exact ⟨hxney, hxS⟩
      have hM'tf : M'.toFinset.card = M0.toFinset.card + 2 := by
        rw [hM', Multiset.toFinset_cons, Multiset.toFinset_cons,
          Finset.card_insert_of_notMem hxni, Finset.card_insert_of_notMem hyS]
      have hexc : M'.card - M'.toFinset.card ≤ e := by
        rw [hM'card, hM'tf]; omega
      obtain ⟨N, hNnd, hNA, hNsum, hNcard⟩ :=
        ih M' hexc (by omega) hM'A hM'rep
      exact ⟨N, hNnd, hNA, by rw [hNsum, hM'sum], by rw [hNcard, hM'card]⟩

/-- Distinctification: an `h`-fold sum (`h ≤ m`, repetitions allowed) of elements of an `m`-good
core of `A` is a sum of distinct elements of `A`. -/
theorem goodcoreM_distinctify (A G : Finset ℕ) (m : ℕ) (hgood : GoodCoreM A G m) {h t : ℕ}
    (hh : h ≤ m) (ht : 0 < t) (hrep : hfold G h t) :
    ∃ B ⊆ A, B.Nonempty ∧ B.sum id = t := by
  obtain ⟨f, hfG, hfsum⟩ := hrep
  set M : Multiset ℕ := (Finset.univ : Finset (Fin h)).val.map f with hM
  have hMcard : M.card ≤ m := by
    rw [hM]; simpa using hh
  have hMsum : M.sum = t := by
    rw [hM]; simpa [Finset.sum] using hfsum
  have hMA : ∀ x ∈ M, x ∈ A := by
    intro x hx; rw [hM] at hx; simp only [Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx; exact hgood.1 (hfG i)
  have hMrep : ∀ x, 2 ≤ M.count x → x ∈ G := by
    intro x hx2
    by_cases hxM : x ∈ M
    · rw [hM] at hxM; simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hxM; obtain ⟨i, rfl⟩ := hxM; exact hfG i
    · exact absurd (Multiset.count_pos.mp (by omega)) hxM
  obtain ⟨N, hNnodup, hNA, hNsum, hNcard⟩ :=
    goodcoreM_distinctify_ms A G m hgood M hMcard hMA hMrep
  have hNt : N.sum = t := by rw [hNsum, hMsum]
  have hNne : N ≠ 0 := by
    rintro rfl; simp only [Multiset.sum_zero] at hNt; omega
  refine ⟨N.toFinset, ?_, ?_, ?_⟩
  · intro x hx; exact hNA x (Multiset.mem_toFinset.mp hx)
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hNne
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  · calc N.toFinset.sum id
        = (N.toFinset.val.map id).sum := rfl
      _ = N.toFinset.val.sum := by rw [Multiset.map_id]
      _ = N.dedup.sum := by rw [Multiset.toFinset_val]
      _ = N.sum := by rw [Multiset.Nodup.dedup hNnodup]
      _ = t := hNt

open scoped Classical in
/-- Good/bad split with threshold `ℓ` (generalises `good_core_split`, which is the case `ℓ = 10`):
the elements of `A ⊆ [1,E]` that are midpoints of at most `ℓ` three-term progressions of `A` number
at most `(36ℓ+2)·r₃(E+1)`. -/
lemma roth_core_split (E : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 E) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (A.filter (fun a => (A.filter (fun x => x < a ∧ 2 * a - x ∈ A)).card ≤ ℓ)).card
      ≤ (36 * ℓ + 2) * rothNumberNat (E + 1) := by
  set C : Finset ℕ := A.filter (fun a => (A.filter (fun x => x < a ∧ 2 * a - x ∈ A)).card ≤ ℓ)
    with hCdef
  have hCA : C ⊆ A := Finset.filter_subset _ _
  set D : Finset (Finset ℕ) :=
    C.biUnion (fun y => (C.filter (fun x => x < y ∧ 2 * y - x ∈ C)).image
      (fun x => ({x, y, 2 * y - x} : Finset ℕ))) with hDdef
  have hd3 : ∀ e ∈ D, e ⊆ C ∧ e.card = 3 := by
    intro e he
    rw [hDdef, Finset.mem_biUnion] at he
    obtain ⟨y, hyC, he⟩ := he
    rw [Finset.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    rw [Finset.mem_filter] at hx
    obtain ⟨hxC, hxy, hzC⟩ := hx
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hxC
      · exact hyC
      · exact hzC
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hDcard : D.card ≤ ℓ * C.card := by
    calc D.card ≤ ∑ y ∈ C, ((C.filter (fun x => x < y ∧ 2 * y - x ∈ C)).image
              (fun x => ({x, y, 2 * y - x} : Finset ℕ))).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ C, (C.filter (fun x => x < y ∧ 2 * y - x ∈ C)).card :=
            Finset.sum_le_sum (fun y _ => Finset.card_image_le)
      _ ≤ ∑ y ∈ C, ℓ := by
            refine Finset.sum_le_sum (fun y hyC => ?_)
            have hsub : C.filter (fun x => x < y ∧ 2 * y - x ∈ C)
                ⊆ A.filter (fun x => x < y ∧ 2 * y - x ∈ A) := by
              intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hCA hx.1, hx.2.1, hCA hx.2.2⟩
            have hle := Finset.card_le_card hsub
            have hℓy := (Finset.mem_filter.mp hyC).2
            omega
      _ = ℓ * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨I, hIC, hIind, hIcard⟩ := hypergraph_indep C D ℓ hℓ hd3 hDcard
  have hIfree : ThreeAPFree (I : Set ℕ) := by
    rw [threeAPFree_iff_eq_right]
    intro a ha b hb c hc habc
    by_contra hac
    have hkey : ∀ x z : ℕ, x ∈ I → z ∈ I → x < z → x + z = b + b → False := by
      intro x z hx hz hxz hxz2
      have hzeq : 2 * b - x = z := by omega
      have hmem : ({x, b, z} : Finset ℕ) ∈ D := by
        rw [hDdef, Finset.mem_biUnion]
        refine ⟨b, hIC hb, ?_⟩
        rw [Finset.mem_image]
        exact ⟨x, Finset.mem_filter.mpr ⟨hIC hx, by omega, by rw [hzeq]; exact hIC hz⟩, by rw [hzeq]⟩
      have hsub : ({x, b, z} : Finset ℕ) ⊆ I := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [hx, hb, hz]
      exact hIind _ hmem hsub
    rcases lt_or_gt_of_ne hac with h | h
    · exact hkey a c ha hc h habc
    · exact hkey c a hc ha h (by omega)
  have hIlt : ∀ x ∈ I, x < E + 1 := by
    intro x hx
    have := hA (hCA (hIC hx))
    rw [Finset.mem_Icc] at this; omega
  have hIroth : I.card ≤ rothNumberNat (E + 1) :=
    ThreeAPFree.le_rothNumberNat I hIfree hIlt rfl
  calc C.card ≤ (36 * ℓ + 2) * I.card := hIcard
    _ ≤ (36 * ℓ + 2) * rothNumberNat (E + 1) := Nat.mul_le_mul_left _ hIroth

/-- Large good core with threshold `ℓ+1`: for every `α`, a set `A ⊆ [1,E]` of size `≥ (α+ε)E`
contains `G` of size `≥ (α+ε/2)E` all of whose elements are midpoints of `≥ ℓ+1` three-term
progressions of `A` (for all large `E`). -/
lemma roth_core_exists (α ε : ℝ) (hε : 0 < ε) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ E₀ : ℕ, ∀ E : ℕ, E₀ ≤ E → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 E →
      (α + ε) * E ≤ (A.card : ℝ) →
      ∃ G ⊆ A, (∀ g ∈ G, ℓ + 1 ≤ (A.filter (fun x => x < g ∧ 2 * g - x ∈ A)).card)
        ∧ (α + ε / 2) * E ≤ (G.card : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 36 * ℓ + 2 := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ := roth_small_nat K ε hε
  refine ⟨E₀, fun E hE A hA hden => ?_⟩
  set G : Finset ℕ :=
    A.filter (fun a => ℓ + 1 ≤ (A.filter (fun x => x < a ∧ 2 * a - x ∈ A)).card) with hG
  set C : Finset ℕ :=
    A.filter (fun a => (A.filter (fun x => x < a ∧ 2 * a - x ∈ A)).card ≤ ℓ) with hC
  have hsplit : C.card ≤ K * rothNumberNat (E + 1) := by
    rw [hK]; exact roth_core_split E A hA ℓ hℓ
  have hCeq : C = A.filter
      (fun a => ¬ (ℓ + 1 ≤ (A.filter (fun x => x < a ∧ 2 * a - x ∈ A)).card)) := by
    rw [hC]; apply Finset.filter_congr; intro a _; constructor <;> intro h <;> omega
  have hGC : G.card + C.card = A.card := by
    rw [hG, hCeq]; exact Finset.filter_card_add_filter_neg_card_eq_card _
  have hCle : (C.card : ℝ) ≤ (K : ℝ) * (rothNumberNat (E + 1) : ℝ) := by exact_mod_cast hsplit
  have hroth := hE₀ E hE
  refine ⟨G, Finset.filter_subset _ _, fun g hg => (Finset.mem_filter.mp hg).2, ?_⟩
  have hGCr : (G.card : ℝ) + (C.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hGC
  linarith [hden, hCle, hroth, hGCr]


end JSP000299.UpstreamRoth
