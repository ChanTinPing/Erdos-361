import JSP000299.S8.SmallMultiplicity
import JSP000299.S8.Shrinking
import JSP000299.Certificates.CentralRealization

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- All positive multiplicities with at least sixteen layers. Two
balanced blocks replace an unbounded list of small-modulus cases. -/
theorem quarter_small_positive (F : ℝ→ℝ) {A : ℝ}
    (hAhi : A≤C₀/16) (hT : TrueAperyModulus F N₀ A)
    (hz : ∀ t≤A,F t=0) : F C₀≤1 := by
  let q : ℝ := (32/9 : ℝ)/A+1/2
  let m := ⌈q⌉₊
  let D := C₀-(m:ℝ)*A
  have ha := hT.positive
  have hq : 0<q := by dsimp only [q]; positivity
  have hqA : q*A=32/9+A/2 := by dsimp only [q]; field_simp <;> ring
  have hmLo : 32/9+A/2≤(m:ℝ)*A := by
    rw [←hqA]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil q) ha.le
  have hmHi : (m:ℝ)*A<32/9+3*A/2 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq.le) ha
    change (m:ℝ)*A<(q+1)*A at h
    nlinarith only [h,hqA]
  have hmP : 1≤m := by
    by_contra! h
    have he : m=0 := by omega
    norm_num [he] at hmLo
    linarith only [ha,hmLo]
  have hD0 : 0≤D := by dsimp only [D]; linarith only [hmHi,hAhi]
  have hh : 4*(m-1)/2=2*(m-1) := by omega
  have hbudget : (4:ℝ)*C₀≤N₀+(((4*(m-1)/2:ℕ):ℝ)+1)*A := by
    rw [hh,Nat.cast_mul,Nat.cast_sub hmP]
    norm_num
    linarith only [hmLo]
  have H₁ := JSP000299.balanced_apery_window F N₀ A C₀ 4 m (by decide) hT
    (by linarith only [hmHi,hAhi]) hbudget
  change 4*(F C₀-F D)≤(m:ℝ)*A at H₁
  let k : ℕ := ⌊D/A⌋₊
  have hkLower : (k:ℝ)*A≤D := by
    have h := Nat.floor_le (div_nonneg hD0 ha.le)
    exact (le_div_iff₀ ha).1 h
  have hkUpper : D<A+(k:ℝ)*A := by
    have h := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one (D/A))
    change D<((k:ℝ)+1)*A at h
    linarith only [h]
  have hb₂ : (16:ℝ)*D≤N₀+(((16*(k-1)/2:ℕ):ℝ)+1)*A := by
    have hL : (16:ℝ)*D≤N₀ := by dsimp only [D]; linarith only [hmLo,ha]
    exact hL.trans (le_add_of_nonneg_right (by positivity))
  have H₂ := JSP000299.balanced_apery_window F N₀ A D 16 k (by decide) hT hkLower hb₂
  change 16*(F D-F (D-(k:ℝ)*A))≤(k:ℝ)*A at H₂
  have hZero : F (D-(k:ℝ)*A)=0 := hz _ (by linarith only [hkUpper])
  rw [hZero,sub_zero] at H₂
  dsimp only [D] at hkLower
  linarith only [H₁,H₂,hmHi,hAhi,hkLower]

/-- The zero limit is not treated as a positive real modulus. Instead,
four physical finite windows plus a separate tiny-cap bound pay it. -/
theorem quarter_small_zero
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 0)) : F C₀≤1 := by
  have H := JSP000299.shrinking_multiplicity_fourWindow p n a (C:=C₀) (D:=11/20)
    (by norm_num) (by norm_num) (by norm_num) hn hd
    (ha.mono (fun _ H=>⟨H.1,H.2.1⟩)) hN hA
  have H' := JSP000299.shrinking_multiplicity_profile_bound p n a 24 (by decide) (C:=11/20)
    (by norm_num) (by norm_num) hA hN hn hd ha
  linarith only [H,H']

end JSP000299.Certificates
