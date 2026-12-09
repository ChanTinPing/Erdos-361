import JSP000299.LevProfileExtract

open Filter Topology
namespace JSP000299

/-- Exact physical Lev offset at a limiting actual section with stabilized
integer difference gcd and normalized anti-density. -/
theorem lev_profile_physicalOffset_tendsto
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ}
    {a b : ℕ→ℕ} {A B w : ℝ} {g κ : ℕ}
    (hscale : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ) :
    Tendsto (fun i => (g:ℝ)*(levLeftOffset (P i) (a i) (b i):ℝ)/scale i)
      atTop (𝓝 ((κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w))) := by
  let G : ℝ := ((κ:ℝ)+1) * (g:ℝ)
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
  have H := (((hB.sub hA).const_mul 2).sub (hP.const_mul G)).add
    (hinv.const_mul (2*(G-(g:ℝ))))
  have H' := H.const_mul (κ:ℝ)
  simp only [mul_zero,add_zero] at H'
  apply H'.congr'
  filter_upwards [hsrc] with i hi
  have hκ : ((b i-a i)/g-1)/((P i).card-2)=κ := by simpa only [levKappa,hi.step] using hi.antiDensity
  have HE := lev_physical_offset_eq (P i) hi.increasing.le hi.max_mem hi.step hκ
  have HC := congrArg (fun x : ℤ => (x:ℝ)) HE
  push_cast at HC
  rw [Nat.cast_sub (show 2≤(P i).card from (by decide : 2≤3).trans hi.three),Nat.cast_ofNat] at HC
  change _ = (g:ℝ)*(levLeftOffset (P i) (a i) (b i):ℝ)/scale i
  rw [HC]
  dsimp only [G]
  ring

/-- A fixed real window strictly inside the translated k-fold physical Lev
interval contains no actual selected integer in the required congruence.
The quantifier over all selected shifts is *inside* the eventual statement.
Each shift is t repetitions of the same actual selected integer. -/
theorem lev_eventually_no_selected_residue_window
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ}
    (a b n u v : ℕ→ℕ) (k t g κ : ℕ) (hk : 2*κ≤k)
    {A B U V N w : ℝ}
    (hscale : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hU : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 V))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hW : (t:ℝ)*V<N)
    (hL : let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
          (t:ℝ)*V+(k:ℝ)*A+D < N)
    (hR : let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
          N < (t:ℝ)*U+(k:ℝ)*B-D) :
    ∀ᶠ i in atTop, ∀ x, u i≤x → x≤v i → x∈S i →
      (g:ℤ)∣(n i:ℤ)-(t:ℤ)*x-(k:ℤ)*a i → False := by
  let d (i : ℕ) := (g:ℝ)*(levLeftOffset (P i) (a i) (b i):ℝ)
  have hD := lev_profile_physicalOffset_tendsto hscale hA hB hP hsrc
  have HL := (((hV.const_mul (t:ℝ)).add (hA.const_mul (k:ℝ))).add hD).eventually_lt hN hL
  have HR := hN.eventually_lt (((hU.const_mul (t:ℝ)).add (hB.const_mul (k:ℝ))).sub hD) hR
  have HW := (hV.const_mul (t:ℝ)).eventually_lt hN hW
  filter_upwards [HL,HR,HW,hn,hsrc,hscale.eventually (eventually_gt_atTop (0:ℝ))]
    with i hl hr hw hni hi hs
  intro x hxl hxr hx hCong
  have xl : (u i:ℝ)≤(x:ℝ) := by exact_mod_cast hxl
  have xr : (x:ℝ)≤(v i:ℝ) := by exact_mod_cast hxr
  have ht0 : 0≤(t:ℝ) := by positivity
  have lt₁ := mul_le_mul_of_nonneg_left xl ht0
  have lt₂ := mul_le_mul_of_nonneg_left xr ht0
  have hl' : (t:ℝ)*(v i:ℝ)+(k:ℝ)*(a i:ℝ)+d i < (n i:ℝ) := by
    apply (div_lt_div_iff_of_pos_right hs).mp
    simpa only [d,add_div,mul_div_assoc] using hl
  have hr' : (n i:ℝ) < (t:ℝ)*(u i:ℝ)+(k:ℝ)*(b i:ℝ)-d i := by
    apply (div_lt_div_iff_of_pos_right hs).mp
    simpa only [d,sub_div,add_div,mul_div_assoc] using hr
  have hli : ((t*x:ℕ):ℤ)+(k:ℤ)*(a i:ℤ)+(g:ℤ)*levLeftOffset (P i) (a i) (b i)≤(n i:ℤ) := by
    have H : (t:ℝ)*(x:ℝ)+(k:ℝ)*(a i:ℝ)+d i ≤ (n i:ℝ) := by linarith only [hl',lt₂]
    dsimp only [d] at H
    exact_mod_cast H
  have hri : (n i:ℤ)≤((t*x:ℕ):ℤ)+(k:ℤ)*(b i:ℤ)-(g:ℤ)*levLeftOffset (P i) (a i) (b i) := by
    have H : (n i:ℝ) ≤ (t:ℝ)*(x:ℝ)+(k:ℝ)*(b i:ℝ)-d i := by linarith only [hr',lt₁]
    dsimp only [d] at H
    exact_mod_cast H
  have hwn : t*x≤n i := by
    have H : (t:ℝ)*(v i:ℝ)<(n i:ℝ) := by
      apply (div_lt_div_iff_of_pos_right hs).mp
      simpa only [mul_div_assoc] using hw
    exact_mod_cast (lt₂.trans H.le)
  have hκ : ((b i-a i)/g-1)/((P i).card-2)=κ := by simpa only [levKappa,hi.step] using hi.antiDensity
  apply hni
  refine lev_physical_band_forces_semigroup_mem (S i) (P i) (h:=k) hi.bounds hi.min_mem hi.max_mem
    hi.increasing hi.included hi.three (by simpa only [Nat.nsmul_eq_mul] using (S i).nsmul_mem hx t) hwn
    ?_ ?_ ?_
  · rwa [hi.step,hκ]
  · simpa only [hi.step,Nat.cast_mul] using hCong
  · rw [hi.step]
    exact Finset.mem_Icc.mpr ⟨hli,hri⟩

end JSP000299
