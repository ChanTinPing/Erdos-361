import JSP000299.IntervalConstruction

open scoped BigOperators

namespace JSP000299

private theorem generator_bands_separated {n k i : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hgen : n / (k + 1) + 1 ≤ (n - 1) / k) (hi : 0 < i) (hik : i ≤ k) :
    i * ((n - 1) / k) < (i + 1) * (n / (k + 1) + 1) := by
  let L := n / (k + 1) + 1
  let U := (n - 1) / k
  have hL : L ∈ OpenGenerators n k := (mem_openGenerators_iff_bounds hn hk).2 ⟨le_rfl, hgen⟩
  have hU : U ∈ OpenGenerators n k := (mem_openGenerators_iff_bounds hn hk).2 ⟨hgen, le_rfl⟩
  have lo : n < (k + 1) * L := hL.2.1
  have up : k * U < n := hU.2.2
  have hkpos : 0 < (i + 1) * k := Nat.mul_pos (by omega) hk
  have hipos : 0 < i * (k + 1) := Nat.mul_pos hi (by omega)
  have hcross : i * (k + 1) ≤ (i + 1) * k := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have hscaled : (k * (k + 1)) * (i * U) < (k * (k + 1)) * ((i + 1) * L) := by
    calc
      _ = (i * (k + 1)) * (k * U) := by ring
      _ < (i * (k + 1)) * n := (Nat.mul_lt_mul_left hipos).2 up
      _ ≤ ((i + 1) * k) * n := Nat.mul_le_mul_right n hcross
      _ < ((i + 1) * k) * ((k + 1) * L) := (Nat.mul_lt_mul_left hkpos).2 lo
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Exact finite lower bound by all truncated bands of the strict
open-interval construction. It holds for any integer cutoff E, and its
summands are the true integer cardinalities, including an empty band. -/
theorem extremum_ge_sum_interval_bands {n k j E : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hj : j ≤ k) (hgen : n / (k + 1) + 1 ≤ (n - 1) / k) :
    (∑ i ∈ Finset.Icc 1 j, (min E (i * ((n - 1) / k)) + 1 -
       i * (n / (k + 1) + 1))) ≤ extremum E n := by
  let L := n / (k + 1) + 1
  let U := (n - 1) / k
  let band (i : ℕ) : Finset ℕ := Finset.Icc (i * L) (min E (i * U))
  let indices : Finset ℕ := Finset.Icc 1 j
  let A := indices.biUnion band
  have hsep {i i' : ℕ} (hi : i ∈ indices) (hlt : i < i') : Disjoint (band i) (band i') := by
    have hip := Finset.mem_Icc.mp hi
    have hfirst : i * U < (i + 1) * L :=
      generator_bands_separated hn hk hgen hip.1 (hip.2.trans hj)
    have hsecond : (i + 1) * L ≤ i' * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hupper := (Finset.mem_Icc.mp hxi).2.trans (min_le_right _ _)
    have hlower := (Finset.mem_Icc.mp hxj).1
    exact (lt_irrefl x) (hupper.trans_lt (hfirst.trans_le (hsecond.trans hlower)))
  have hpairs : (↑indices : Set ℕ).PairwiseDisjoint band := by
    intro i hi i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep hi hlt
    · exact (hsep hi' hgt).symm
  have hcap : A ⊆ Finset.Icc 1 E := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hp := Finset.mem_Icc.mp hxi
    have hi0 := (Finset.mem_Icc.mp hi).1
    have hpos : 0 < i * L := Nat.mul_pos hi0 (Nat.zero_lt_succ _)
    exact Finset.mem_Icc.mpr ⟨hpos.trans_le hp.1, hp.2.trans (min_le_left _ _)⟩
  have hav : Erdos361.Statement.Avoids A n :=
    avoids_of_subset_submonoid n (intervalMonoid n k) (target_not_mem_intervalMonoid hn) A
      (fun x hx => by
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        have hp := Finset.mem_Icc.mp hxi
        exact mem_intervalMonoid_of_band hn hk hgen hp.1 (hp.2.trans (min_le_right _ _)))
  have hbound := extremum_ge_card A hcap hav
  change (indices.biUnion band).card ≤ extremum E n at hbound
  rw [Finset.card_biUnion hpairs] at hbound
  simpa only [indices, band, Nat.card_Icc, L, U] using hbound

end JSP000299
