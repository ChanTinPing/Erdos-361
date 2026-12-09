import JSP000299.S8.ThreeLayerSetup
import JSP000299.LevActualShiftObstruction

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- The two ordinary rows at a selected modulus b transmit the low
three-layer proof to just the genuine high earliest endpoint. -/
theorem low_true_twoLayer_score
    (F : ℝ→ℝ) (b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hlo : 37/28≤b) (hlo' : 48/35≤b) (hhi : b≤8/5)
    (hzero : F (capR-2*b)=0) : F capR≤1 := by
  let C := capR
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have hr1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-b)
    (by rw [hc]; positivity) (by linarith only [hc,hhi]) (by norm_num; linarith only [hc,hn,hlo])
  have hr2 := apery_replicate_bound F hT 4
    (t:=C-b) (by linarith only [hc,hhi]) (by norm_num; linarith only [hc,hn,hlo'])
  norm_num [aperyMass] at hr1 hr2
  have hz : F (C-b-b)=0 := by
    rw [show C-b-b=capR-2*b by dsimp only [C]; ring]
    exact hzero
  rw [hz] at hr1 hr2
  linarith only [hr1,hr2,hhi]

/-- Low-A analytic exclusion, using only the eventual parity of n and
the exact first two Lev growth parameters of the early section. -/
theorem low_early_max_large
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {P : ℕ→Finset ℕ}
    (n a b : ℕ→ℕ) {A B w : ℝ} {g κ : ℕ}
    (hr : Tendsto r atTop atTop) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hP : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hg : 0<g) (hκ : 0<κ) (hspan : (g:ℝ)*(κ:ℝ)*w≤B-A)
    (ha0 : 7/6≤A) (ha1 : A≤17/14) (hw0 : 2/15<w) :
    (capR-A)/2<B := by
  by_contra! hsmall
  have hc : capR=59/14 := rfl
  have hn0 : targetR=10 := rfl
  have hprod : g*κ<3 := by
    by_contra! hh
    have hR : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hh
    have H := mul_le_mul_of_nonneg_right hR (show 0≤w by linarith only [hw0])
    linarith only [H,hspan,hsmall,ha0,hc,hw0]
  have hcases : (g=1 ∧ κ=1) ∨ (g=1 ∧ κ=2) ∨ (g=2 ∧ κ=1) := by
    have hg' := Nat.le_mul_of_pos_right g hκ
    have hk' := Nat.le_mul_of_pos_left κ hg
    by_cases h : g=1
    · omega
    · have h2 : g=2 := by omega
      rw [h2] at hprod
      omega
  have hZero : Tendsto (fun i : ℕ => ((0:ℕ):ℝ)/r i) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  have hfold (k : ℕ) (hk : 2*κ≤k)
      (hcong : ∀ᶠ i in atTop, (g:ℤ) ∣ (n i:ℤ)-(k:ℤ)*(a i:ℤ)) :
      let δ := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
      targetR≤(k:ℝ)*A+δ ∨ (k:ℝ)*B-δ≤targetR := by
    have H := lev_actual_shift_obstruction a b n (fun _ => 0) k 0 g κ hk hr hA hB hN
      hZero hw hP hn (Eventually.of_forall (fun i => (S i).zero_mem))
      (by simpa only [Nat.cast_zero,zero_mul,sub_zero] using hcong)
      (by norm_num [targetR])
    simpa only [Nat.cast_zero,zero_mul,zero_add] using H
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at hspan
    have h8 := hfold 8 (by decide) (Eventually.of_forall (fun _ => by simp))
    have h7 := hfold 7 (by decide) (Eventually.of_forall (fun _ => by simp))
    norm_num at h8 h7
    rcases h8 with h8|h8
    · rcases h7 with h7|h7 <;> linarith only [h7,h8,hspan,hsmall,hc,hn0,ha0,ha1,hw0]
    · linarith only [h8,hspan,hn0,ha0,hw0]
  · norm_num at hspan
    have h8 := hfold 8 (by decide) (Eventually.of_forall (fun _ => by simp))
    have h7 := hfold 7 (by decide) (Eventually.of_forall (fun _ => by simp))
    norm_num at h8 h7
    rcases h8 with h8|h8
    · rcases h7 with h7|h7 <;> linarith only [h7,h8,hspan,hsmall,hc,hn0,ha0,ha1,hw0]
    · linarith only [h8,hspan,hn0,ha0,hw0]
  · norm_num at hspan
    have hcong : ∀ᶠ i in atTop, (2:ℤ)∣(n i:ℤ)-8*(a i:ℤ) := by
      filter_upwards [hdiv 2 (by decide)] with i hi
      have hni : (2:ℤ)∣(n i:ℤ) := by exact_mod_cast hi
      exact dvd_sub hni (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣8) _)
    have h8 := hfold 8 (by decide) (by exact hcong)
    norm_num at h8
    rcases h8 with h8|h8 <;> linarith only [h8,hspan,hsmall,hc,hn0,ha0,ha1,hw0]

end JSP000299.S8
