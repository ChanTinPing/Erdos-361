import JSP000299.Certificates.CentralSelectedLimits

open Filter Topology
namespace JSP000299
open Certificates

/-- A physical point occurs along a subsequence of actually selected
integers, regardless of whether it carries positive local mass. -/
def SelectedLimit (S : ℕ → AddSubmonoid ℕ) (scale : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ (φ x : ℕ → ℕ), StrictMono φ ∧
    (∀ᶠ i in atTop, x i∈S (φ i)) ∧
    Tendsto (fun i => (x i:ℝ)/scale (φ i)) atTop (𝓝 b)

theorem SelectedLimit_of_tendsto
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {b : ℝ} (x : ℕ→ℕ)
    (hx : ∀ᶠ i in atTop, x i∈S i)
    (hlim : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 b)) :
    SelectedLimit S scale b := ⟨id,x, strictMono_id,hx,hlim⟩

theorem SelectedLimit.add_sequence
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {b c : ℝ}
    (hb : SelectedLimit S scale b) (x : ℕ→ℕ)
    (hx : ∀ᶠ i in atTop, x i∈S i)
    (hlim : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 c)) :
    SelectedLimit S scale (b+c) := by
  obtain ⟨φ,y,hφ,hy,hY⟩ := hb
  let z (i : ℕ) := y i+x (φ i)
  refine ⟨φ,z,hφ,?_,?_⟩
  · filter_upwards [hy,hφ.tendsto_atTop.eventually hx] with i hy' hx'
    exact (S (φ i)).add_mem hy' hx'
  · have H := hY.add (hlim.comp hφ.tendsto_atTop)
    simpa only [z,Function.comp_apply,Nat.cast_add,add_div] using H

theorem SelectedLimit.twice
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {b : ℝ}
    (hb : SelectedLimit S scale b) : SelectedLimit S scale (2*b) := by
  obtain ⟨φ,y,hφ,hy,hY⟩ := hb
  refine ⟨φ,(fun i => y i+y i),hφ,hy.mono (fun i h => (S (φ i)).add_mem h h),?_⟩
  have H := hY.add hY
  rw [show b+b=2*b by ring] at H
  simpa only [Nat.cast_add,add_div] using H

/-- If no subsequential selected point lies inside a real interval, the
continuous true prefix has no mass there. No exclusion at the endpoints
is needed. -/
theorem profile_constant_of_no_selected_open
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) {s t : ℝ} (hs : 0≤s) (hst : s≤t)
    (hbad : ∀ b, s<b→b<t→¬SelectedLimit S scale b) : F t=F s := by
  obtain ⟨hmono,_,hunit⟩ := realized_standard_prefix_bounds p
  apply le_antisymm _ (hmono hst)
  by_contra! hg
  have hst' : s<t := by
    by_contra! h
    exact not_lt_of_ge (hmono h) hg
  let δ := min ((F t-F s)/4) ((t-s)/4)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ≤(F t-F s)/4 := min_le_left _ _
  have hδ₂ : δ≤(t-s)/4 := min_le_right _ _
  have hb : F (s+δ)<F (t-δ) := by
    have hl := hunit s (s+δ) (by linarith)
    have hr := hunit (t-δ) t (by linarith)
    linarith
  obtain ⟨φ,hφ,x,B,hB,hx,hlim⟩ :=
    exists_realized_modulus_of_prefix_growth p (s:=s+δ) (t:=t-δ) (by linarith)
    (by linarith) hb
  exact hbad B (by have H := hB.1; linarith) (by have H := hB.2; linarith) ⟨φ,x,hφ,hx,hlim⟩

end JSP000299
