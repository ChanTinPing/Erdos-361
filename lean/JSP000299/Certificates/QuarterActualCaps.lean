import JSP000299.Certificates.QuarterActualProfile
import JSP000299.Certificates.OrdinaryAll

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem exists_ordinary8to16 (A : ℝ) (hLo : C₀/17≤A) (hHi : A≤C₀/8) :
    ∃ L : ℕ, (8≤L ∧ L≤16) ∧ C₀/((L:ℝ)+1)≤A ∧ A≤C₀/(L:ℝ) := by
  have hPos : 0<A := (by norm_num : (0:ℝ)<C₀/17).trans_le hLo
  have h8 : (8:ℝ)≤C₀/A := (le_div_iff₀ hPos).2 (by linarith only [hHi])
  have h17 : C₀/A≤17 := (div_le_iff₀ hPos).2 (by linarith only [hLo])
  let L := min 16 ⌊C₀/A⌋₊
  have hL0 : 8≤L := le_min (by decide) (Nat.le_floor h8)
  have hL1 : L≤16 := min_le_left _ _
  have hUp : (L:ℝ)≤C₀/A := by
    have h := Nat.floor_le (by positivity : 0≤C₀/A)
    have h' : (L:ℝ)≤(⌊C₀/A⌋₊:ℝ) := by
      exact_mod_cast (show L≤⌊C₀/A⌋₊ from min_le_right _ _)
    exact h'.trans h
  have hLow : C₀/A≤(L:ℝ)+1 := by
    by_cases hx : ⌊C₀/A⌋₊≤16
    · change C₀/A≤((min 16 ⌊C₀/A⌋₊:ℕ):ℝ)+1
      rw [min_eq_right hx]
      exact (Nat.lt_floor_add_one _).le
    · have he : L=16 := min_eq_left (le_of_not_ge hx)
      simpa only [he,Nat.cast_ofNat,show (16:ℝ)+1=17 by norm_num] using h17
  have hLpos : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  refine ⟨L,⟨hL0,hL1⟩,?_,?_⟩
  · exact (div_le_iff₀ (by linarith only [hLpos] : (0:ℝ)<(L:ℝ)+1)).2
      (by have h := (div_le_iff₀ hPos).1 hLow; rwa [mul_comm] at h)
  · exact (le_div_iff₀ hLpos).2 (by have h := (le_div_iff₀ hPos).1 hUp; rwa [mul_comm] at h)

/-- Outer two four-layer strips and the complete 8–16 layer region, from a
common true integer limiting prefix. No profile inequality is assumed. -/
theorem actualQuarter_cap_bound
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ} (hA0 : 0<A)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hmin : ∀ᶠ i in atTop,∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hRange : (C₀/5≤A ∧ A≤101/117) ∨ (1≤A ∧ A≤C₀/4) ∨ (C₀/17≤A ∧ A≤C₀/8)) :
    F C₀≤1 := by
  have hf := actualQuarter_family p n a hA0 hn hd ha0 ha hmin hN hA
  have hZ := realized_prefix_vanish_to_least p a hmin hA
  have four (hA' : C₀/5≤A) (h : fourQuarterLayers (actualQuarter F A)≤1) : F C₀≤1 := by
    have htail : F (C₀-(4:ℕ)*A)=0 := hZ _ (by linarith only [hA'])
    have eq : fourQuarterLayers (actualQuarter F A)=(∑ i : Fin 4, actualQuarter F A (4*i.val)) := by
      norm_num [fourQuarterLayers,Fin.sum_univ_succ,add_assoc]
    rwa [eq,sum_actualQuarter,htail,sub_zero] at h
  rcases hRange with hLo|hM|hMany
  · exact four hLo.1 (outerLow_strip (by linarith only [hLo.1]) hLo.2 hf)
  · exact four (by linarith only [hM.1]) (outerHigh_strip hM.1 (by linarith only [hM.2]) hf)
  · obtain ⟨L,hL,hLlo,hLhi⟩ := exists_ordinary8to16 A hMany.1 hMany.2
    have hLlo' : (37:ℝ)/(9*((L:ℝ)+1))≤A := by rw [←div_div]; exact hLlo
    have hLhi' : A≤(37:ℝ)/(9*(L:ℝ)) := by rw [←div_div]; exact hLhi
    have hu := ordinaryLayers8to16 hL hLlo' hLhi' hf
    have htl : F (C₀-(L:ℝ)*A)=0 := by
      apply hZ
      have hn : 0<(L:ℝ)+1 := by positivity
      have hmain := (div_le_iff₀ hn).1 hLlo
      linarith only [hmain,show A*((L:ℝ)+1)=(L:ℝ)*A+A by ring]
    rwa [sum_actualQuarter,htl,sub_zero] at hu

#print axioms actualQuarter_cap_bound

end JSP000299.Certificates
