import JSP000299.Apery
import JSP000299.KneserCount
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

open scoped Pointwise

namespace JSP000299

/-- The omitted target has nontrivial image in the quotient by the row stabilizer.
Consequently, if every positive integer up to `K` divides the target, each
stabilizer has at most `a / (K+1)` elements. -/
theorem zmod_addStab_card_le_of_omitted_cast {a : ℕ} [NeZero a]
    (A : Finset (ZMod a)) (h0 : (0 : ZMod a) ∈ A) (n K : ℕ)
    (hn : (n : ZMod a) ∉ A) (hdiv : ∀ d : ℕ, 0 < d → d ≤ K → d ∣ n) :
    A.addStab.card ≤ a / (K + 1) := by
  classical
  let H : AddSubgroup (ZMod a) := AddAction.stabilizer (ZMod a) (A : Set (ZMod a))
  let Q := (ZMod a) ⧸ H
  let f : ZMod a →+ Q := QuotientAddGroup.mk' H
  have hAf : A.Nonempty := ⟨0, h0⟩
  have htype : ↥H = ↥A.addStab := by
    change ↥(AddAction.stabilizer (ZMod a) (A : Set (ZMod a))) = ↥A.addStab
    rw [← SetLike.coe_sort_coe, ← Finset.coe_addStab hAf, Finset.coe_sort_coe]
  have hcardH : Nat.card H = A.addStab.card := by
    rw [htype, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hQcard : Nat.card Q * A.addStab.card = a := by
    change Nat.card ((ZMod a) ⧸ H) * A.addStab.card = a
    rw [← hcardH, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H,
      Nat.card_eq_fintype_card, ZMod.card]
  have hindex : K < Nat.card Q := by
    by_contra! hd
    have hDn : Nat.card Q ∣ n := hdiv _ Nat.card_pos hd
    have hm : n • f 1 = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard (f 1)).trans hDn)
    have hFn : f (n : ZMod a) = 0 := by
      calc
        f (n : ZMod a) = f (n • (1 : ZMod a)) := by simp
        _ = n • f 1 := by simp only [map_nsmul]
        _ = 0 := hm
    have hmemH : (n : ZMod a) ∈ H := (QuotientAddGroup.eq_zero_iff _).mp hFn
    have hmemFS : (n : ZMod a) ∈ A.addStab := by
      change (n : ZMod a) ∈ (↑A.addStab : Set (ZMod a))
      rw [Finset.coe_addStab hAf]
      exact hmemH
    have hbad := (Finset.mem_addStab' hAf).mp hmemFS h0
    change (n : ZMod a) + 0 ∈ A at hbad
    exact hn (by simpa using hbad)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).2
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hindex)).trans_eq hQcard

theorem aperyPrefix_zero_mem (S : AddSubmonoid ℕ) (a T : ℕ) :
    (0 : ZMod a) ∈ aperyPrefix S a T := by
  classical
  exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, S.zero_mem⟩, by simp⟩

theorem aperySum_eq_rowSum (S : AddSubmonoid ℕ) (a : ℕ) (Ts : List ℕ) :
    aperySum S a Ts = rowSum (Ts.map (aperyPrefix S a)) := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih =>
      change aperyPrefix S a T + aperySum S a Ts =
        aperyPrefix S a T + rowSum (Ts.map (aperyPrefix S a))
      rw [ih]

/-- Load-bearing finite numerical inequality for every admissible row, at any genuine
modulus in the monoid. The deep-divisibility assumption is finite and explicit. -/
theorem apery_row_cardinality_bound (S : AddSubmonoid ℕ) {a : ℕ} [NeZero a]
    (n K : ℕ) (Ts : List ℕ) (ha : a ∈ S) (hn : n ∉ S) (hsum : Ts.sum < n + a)
    (hlen : 2 ≤ Ts.length) (hdiv : ∀ d : ℕ, 0 < d → d ≤ K → d ∣ n) :
    (Ts.map (fun T => (aperyPrefix S a T).card)).sum ≤
      a + (Ts.length - 2) * (a / (K + 1)) := by
  let Rs := Ts.map (aperyPrefix S a)
  have hzero : ∀ s ∈ Rs, (0 : ZMod a) ∈ s := by
    intro s hs
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hs
    exact aperyPrefix_zero_mem S a T
  have hRsLen : Rs.length = Ts.length := by simp [Rs]
  have hr : (n : ZMod a) ∉ rowSum Rs := by
    rw [← aperySum_eq_rowSum S a Ts]
    exact aperySum_avoids_target S a n Ts ha hn hsum
  have hcount := row_card_sum_le_of_omission Rs hzero (by rwa [hRsLen]) hr
  have hstab := zmod_addStab_card_le_of_omitted_cast (rowSum Rs) (zero_mem_rowSum Rs hzero) n K hr hdiv
  rw [ZMod.card, hRsLen] at hcount
  change (List.map Finset.card (List.map (aperyPrefix S a) Ts)).sum ≤ _ at hcount
  rw [List.map_map] at hcount
  refine hcount.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (Ts.length - 2) hstab) a)

end JSP000299
