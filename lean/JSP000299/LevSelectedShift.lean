import JSP000299.LevSelectedWindowLimit
import JSP000299.SelectedSupport

open Filter Topology
namespace JSP000299

/-- Rank-one Lev excludes an actual subsequential selected position
whenever its t-fold shift moves the forbidden target into the open
k-fold physical band. No density in the forbidden window is assumed. -/
theorem lev_no_selectedLimit_step_one
    {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ}
    (a b n : ℕ→ℕ) (k t κ : ℕ) (hk : 2*κ≤k) {A B N w X : ℝ}
    (hscale : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w))
    (hsrc : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 κ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hW : (t:ℝ)*X<N)
    (hl : let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*w); (t:ℝ)*X+(k:ℝ)*A+D<N)
    (hr : let D := (κ:ℝ)*(2*(B-A)-((κ:ℝ)+1)*w); N<(t:ℝ)*X+(k:ℝ)*B-D) :
    ¬SelectedLimit S scale X := by
  rintro ⟨φ,x,hφ,hxs,hx⟩
  have Hφ := hφ.tendsto_atTop
  let S' := S ∘ φ
  let P' := P ∘ φ
  let scale' := scale ∘ φ
  let a' := a ∘ φ
  let b' := b ∘ φ
  let n' := n ∘ φ
  let u := x
  have hc (i : ℕ) : ((1:ℕ):ℤ) ∣ (n' i:ℤ)-(t:ℤ)*x i-(k:ℤ)*a' i := by simp
  have H := lev_eventually_no_selected_residue_window (S:=S') (P:=P') (scale:=scale')
    a' b' n' u u k t 1 κ hk (hscale.comp Hφ) (hA.comp Hφ) (hB.comp Hφ) hx hx (hN.comp Hφ)
    (hP.comp Hφ) (Hφ.eventually hsrc) (Hφ.eventually hn) hW
    (by simpa only [Nat.cast_one,mul_one] using hl)
    (by simpa only [Nat.cast_one,mul_one] using hr)
  obtain ⟨i,hi,hsel⟩ := (H.and hxs).exists
  exact hi (x i) le_rfl le_rfl hsel (hc i)

end JSP000299
