import JSP000299.Certificates.CentralRealization

open Filter Topology

namespace JSP000299.Certificates.CentralDense

/-- An actual integer interval of members can omit the target only on
one of the two sides in the normalized limit. Endpoints are allowed to
coincide, which is important for the sharp equality neighborhood. -/
theorem mixed_interval_orientation
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} (l r n : ℕ→ℕ)
    {L R N : ℝ} (hs : Tendsto scale atTop atTop)
    (hL : Tendsto (fun i => (l i:ℝ)/scale i) atTop (𝓝 L))
    (hR : Tendsto (fun i => (r i:ℝ)/scale i) atTop (𝓝 R))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hf : ∀ᶠ i in atTop, ∀ z : ℕ, l i≤z → z≤r i → z∈S i)
    (hn : ∀ᶠ i in atTop, n i∉S i) :
    N≤L ∨ R≤N := by
  by_contra! h
  have he := hL.eventually_lt hN h.1
  have hg := hN.eventually_lt hR h.2
  have hbad : ∀ᶠ i in (atTop : Filter ℕ), False := by
    filter_upwards [he,hg,hf,hn,hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi hj hf' hn' hpos
    have hli : l i≤n i := by exact_mod_cast ((div_lt_div_iff_of_pos_right hpos).1 hi).le
    have hri : n i≤r i := by exact_mod_cast ((div_lt_div_iff_of_pos_right hpos).1 hj).le
    exact hn' (hf' (n i) hli hri)
  exact Filter.frequently_false _ hbad.frequently

/-- The three mixed sums in the four-band equality argument use slot
multiplicities (1,1,2,0), (2,2,1,0), and (1,1,1,1). Once the actual
center endpoints have the three corresponding bounds, the total mass
is at most C-N/3. -/
theorem centered_four_band_budget {N C l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : ℝ}
    (h₁ : r₁+r₂+2*r₃≤N) (h₂ : 2*r₁+2*r₂+r₃≤N)
    (h₃ : N≤l₁+l₂+l₃+l₄) (h₄ : r₄≤C) :
    (r₁-l₁)+(r₂-l₂)+(r₃-l₃)+(r₄-l₄)≤C-N/3 := by
  linarith only [h₁,h₂,h₃,h₄]

/-- Center a full-mass interval in each actual finite span (after
normalizing). The seed loss across a mixed fold need only be at most
half the total hole mass of its four or five slots. -/
theorem centered_budget_of_oriented_trim {
    N C a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ d₁ d₂ d₃ d₄ p₁ p₂ p₃ : ℝ}
    (hr₁ : b₁+b₂+2*b₃-p₁≤N) (hr₂ : 2*b₁+2*b₂+b₃-p₂≤N)
    (hl₃ : N≤a₁+a₂+a₃+a₄+p₃) (hc : b₄≤C) (hd₄ : 0≤d₄)
    (hp₁ : 2*p₁≤d₁+d₂+2*d₃) (hp₂ : 2*p₂≤2*d₁+2*d₂+d₃)
    (hp₃ : 2*p₃≤d₁+d₂+d₃+d₄) :
    (b₁-a₁-d₁)+(b₂-a₂-d₂)+(b₃-a₃-d₃)+(b₄-a₄-d₄)≤C-N/3 := by
  linarith only [hr₁,hr₂,hl₃,hc,hp₁,hp₂,hp₃,hd₄]

end JSP000299.Certificates.CentralDense
