import JSP000299.FirstCrossingGeometry
import JSP000299.LevSelectedShift
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299
open Certificates

/-- Close the whole g=1 case of the first crossing's hard two-layer
window via the genuine 7/8 folds and the overlapping 5/6 shifted bands. -/
theorem firstCrossing_rankOne_finish
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (a b n : ℕ→ℕ) (κ : ℕ) {A B w : ℝ}
    (h : FirstCrossHard A B w)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 (20:ℝ)))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 κ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hw : w=F (firstCrossC-A))
    (hzero : F A=0)
    (hs : (κ:ℝ)*w≤B-A) (ht : κ=1 ∨ κ=2) :
    F firstCrossC≤1 := by
  let C := firstCrossC
  let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*w)
  have hC : C=79/14 := rfl
  have hLo := h.a_lo
  have hHi := h.a_hi
  have hzeroLimit : Tendsto (fun i => ((0:ℕ):ℝ)/scale i) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  have hfold (j : ℕ) (hj : 2*κ≤j) :
      20≤(j:ℝ)*A+D ∨ (j:ℝ)*B-D≤20 := by
    have hs' : ∀ᶠ i in atTop, PhysicalLevInput (S i) (P i) (a i) (b i) j (n i) 0 1 κ := by
      filter_upwards [hsrc] with i hi
      exact ⟨hi.bounds,hi.min_mem,hi.max_mem,hi.increasing,hi.included,hi.three,
        (S i).zero_mem,Nat.zero_le _,hi.step,by simpa only [levKappa,hi.step] using hi.antiDensity,
        by simpa only [Nat.cast_one] using Int.one_dvd ((n i:ℤ)-(0:ℕ)-(j:ℤ)*a i)⟩
    have H := lev_limit_excludes_open_physical_band S P a b n (fun _ => 0) scale j 1 κ hj
      p.scaleTop hA hB hN hzeroLimit hP hs' hn
    simpa only [D,Nat.cast_one,mul_one,zero_add] using H
  by_cases hκ : κ=2
  · subst κ
    have H := hfold 7 (by decide)
    have hD : D=4*(B-A)-6*w := by dsimp [D]; ring
    rw [hD] at H
    norm_num only [Nat.cast_ofNat] at H
    have hg := h.g1κ2_seven (by norm_num at hs; exact hs)
    rcases H with x|x
    · exact (not_lt_of_ge x hg.1).elim
    · exact (not_lt_of_ge x hg.2).elim
  have hk1 : κ=1 := by omega
  subst κ
  norm_num at hs
  have hD : D=2*(B-A)-2*w := by norm_num only [D,Nat.cast_one,one_mul,show (1:ℝ)+1=2 by norm_num]
  have hg := h.g1κ1_edges hs
  have h7 := hfold 7 (by decide)
  have h8 := hfold 8 (by decide)
  rw [hD] at h7 h8
  norm_num only [Nat.cast_ofNat] at h7 h8
  have hg7 := h7.resolve_left (not_le_of_gt hg.1)
  have hg8 := h8.resolve_right (not_le_of_gt hg.2)
  have HE := repeated_fixedWindow_endpoint_bound p n 7 (by decide) (U:=A) (V:=C-A)
    (by linarith) (by linarith) hn hN
  rw [hzero,sub_zero,←hw] at HE
  change 7*w≤max (20-7*A) (7*(C-A)-20) at HE
  rw [max_eq_left (by linarith only [hC] : 7*(C-A)-20≤20-7*A)] at HE
  have Hchain := h.g1κ1_upper_chain hs hg7 hg8 HE
  dsimp only at Hchain
  have hflat : F (61/14)=F (C-A) := by
    apply profile_constant_of_no_selected_open p (by linarith) (by linarith)
    intro x hx₁ hx₂
    by_cases hI : x<(20-5*A-D)/2
    · apply lev_no_selectedLimit_step_one a b n 5 2 1 (by decide) p.scaleTop hA hB hN hP hsrc hn
      · norm_num; linarith
      · norm_num; rw [←hD]; linarith
      · norm_num; rw [←hD]; linarith only [hx₁,Hchain.2.1,hD]
    · apply lev_no_selectedLimit_step_one a b n 6 1 1 (by decide) p.scaleTop hA hB hN hP hsrc hn
      · norm_num; linarith
      · norm_num; rw [←hD]; linarith only [hx₂,Hchain.2.2.2,hD]
      · norm_num; rw [←hD]; linarith only [hI,Hchain.2.2.1,hD]
  have H := repeated_fixedWindow_endpoint_bound p n 4 (by decide) (U:=61/14) (V:=C)
    (by norm_num) (by norm_num [hC]) hn hN
  rw [hflat,←hw] at H
  norm_num [hC] at H
  have hh := Hchain.1
  change F (79/14)≤1
  linarith only [H,hh]

end JSP000299
