import JSP000299.LevSelectedWindowLimit

open Filter Topology
namespace JSP000299

/-- A genuine selected shift, including zero, cannot put the forbidden
target strictly inside its congruent physical Lev band. The hypotheses
preserve one same actual subsequence and its finite residue class. -/
theorem lev_actual_shift_obstruction
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ}
    (a b n x : ℕ→ℕ) (k t g κ : ℕ) (hk : 2*κ≤k) {A B N X w : ℝ}
    (hR : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hX : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 X))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hSrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hx : ∀ᶠ i in atTop, x i∈S i)
    (hCong : ∀ᶠ i in atTop, (g:ℤ)∣(n i:ℤ)-(t:ℤ)*x i-(k:ℤ)*a i)
    (hLimit : (t:ℝ)*X<N) :
    let δ := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*(g:ℝ)*w)
    N≤(t:ℝ)*X+(k:ℝ)*A+δ ∨ (t:ℝ)*X+(k:ℝ)*B-δ≤N := by
  dsimp only
  by_contra! h
  have H := lev_eventually_no_selected_residue_window a b n x x k t g κ hk
    hR hA hB hX hX hN hP hSrc hn hLimit h.1 h.2
  obtain ⟨i,⟨hi,hs⟩,hc⟩ := ((H.and hx).and hCong).exists
  exact hi (x i) le_rfl le_rfl hs hc

end JSP000299
