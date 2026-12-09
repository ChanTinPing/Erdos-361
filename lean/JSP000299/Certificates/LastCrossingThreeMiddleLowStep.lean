import JSP000299.LevActualShiftObstruction

open Filter Topology
namespace JSP000299.Certificates

local notation "N₀" => ((28 : ℝ)/3)

/-- The exact broad box replay leaves only a small physical rectangle.
Its upper right corner has B+2A=4, forcing g*κ≤2 with strict excess.
Both endpoints of the resulting three Lev bands are strict already in
the real limit; exact endpoint arithmetic is not needed. -/
theorem lastCrossingThree_smallStepImpossible
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {P : ℕ→Finset ℕ}
    (a b n : ℕ→ℕ) {A B w : ℝ} (g κ : ℕ)
    (hR : Tendsto r atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hSrc : ∀ᶠ i in atTop, JSP000299.LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hdiv : ∀d : ℕ, 0<d→∀ᶠ i in atTop,d∣n i)
    (hg : 0<g) (hκ : 0<κ) (hspan : (g:ℝ)*(κ:ℝ)*w≤B-A)
    (hw : 4/3-A<w) (ha : A≤199/168) (hb : 8/5≤B) (hb' : B≤137/84) : False := by
  have hw0 : 0<w := by linarith only [hw,ha]
  have H : ((g:ℝ)*(κ:ℝ))<3 := by
    by_contra! H
    have hM := mul_le_mul_of_nonneg_right H hw0.le
    linarith only [hspan,hw,ha,hb',hM]
  have HN : g*κ<3 := by exact_mod_cast H
  have hg' := (Nat.le_mul_of_pos_right g hκ).trans_lt HN
  have hκ' := (Nat.le_mul_of_pos_left κ hg).trans_lt HN
  have h0 : Tendsto (fun i : ℕ => ((0:ℕ):ℝ)/r i) atTop (𝓝 0) := by simpa
  have hmem0 : ∀ᶠ i in atTop, (0:ℕ)∈S i := Eventually.of_forall (fun i => (S i).zero_mem)
  have obs (k : ℕ) (hk : 2*κ≤k)
      (hc : ∀ᶠ i in atTop, (g:ℤ)∣(n i:ℤ)-(0:ℤ)*(0:ℕ)-(k:ℤ)*a i) :=
    JSP000299.lev_actual_shift_obstruction a b n (fun _ => 0) k 0 g κ hk
      hR hA hB hN h0 hP hSrc hn hmem0 hc (by norm_num)
  interval_cases g
  · have hc (k : ℕ) : ∀ᶠ i in atTop, ((1:ℕ):ℤ)∣(n i:ℤ)-(0:ℤ)*(0:ℕ)-(k:ℤ)*a i :=
      Eventually.of_forall (fun _ => one_dvd _)
    interval_cases κ
    · have h := obs 7 (by decide) (hc 7)
      norm_num at h hspan
      rcases h with h|h <;> linarith only [h,hspan,hw,ha,hb']
    · have h := obs 7 (by decide) (hc 7)
      norm_num at h hspan
      rcases h with h|h <;> linarith only [h,hspan,hw,ha,hb']
  · have hk : κ=1 := by omega
    subst κ
    have hc : ∀ᶠ i in atTop, ((2:ℕ):ℤ)∣(n i:ℤ)-(0:ℤ)*(0:ℕ)-(6:ℤ)*a i := by
      filter_upwards [hdiv 2 (by decide)] with i hi
      have hn' : (2:ℤ)∣n i := by exact_mod_cast hi
      have h6 : (2:ℤ)∣(6:ℤ)*a i := dvd_mul_of_dvd_left (by decide) _
      simpa using dvd_sub hn' h6
    have h := obs 6 (by decide) hc
    norm_num at h hspan
    rcases h with h|h
    · linarith only [h,hspan,hw,ha,hb']
    · linarith only [h,hw,ha,hb]

end JSP000299.Certificates
