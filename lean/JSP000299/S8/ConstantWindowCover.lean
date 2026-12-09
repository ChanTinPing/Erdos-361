import JSP000299.S8.Base

namespace JSP000299
open Certificates

/-- A list of disjoint cut-out open bands, in increasing order, inside
a fixed bounding window. The ambient prefix may be an arbitrary monotone
one-Lipschitz function. -/
def WindowGaps (lo hi : ℝ) : List (ℝ×ℝ) → Prop
  | [] => lo≤hi
  | (a,b)::xs => lo≤a ∧ a≤b ∧ WindowGaps b hi xs

theorem profile_mass_after_constant_windows (F : ℝ→ℝ)
    (hu : ∀ s t : ℝ,s≤t→F t-F s≤t-s) (lo hi : ℝ) (xs : List (ℝ×ℝ))
    (h : WindowGaps lo hi xs) (hz : ∀ x∈xs,F x.2=F x.1) :
    F hi-F lo≤hi-lo-(xs.map (fun x=>x.2-x.1)).sum := by
  induction xs generalizing lo with
  | nil =>
    simpa only [List.map_nil,List.sum_nil,sub_zero] using hu lo hi h
  | cons x xs ih =>
    obtain ⟨h1,h2,h3⟩ := h
    have hs := hu lo x.1 h1
    have he := hz x (List.mem_cons_self ..)
    have hrest := ih x.2 h3 (fun y hy=>hz y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    linarith only [hs,he,hrest]

/-- Endpoint interpolation for a constant lower/upper bound of a varying
affine cut throughout its closed parameter cell. -/
theorem affine_le_on_real_cell {a b u v lo hi z : ℝ} (h₀ : lo≤z) (h₁ : z≤hi)
    (hlo : a+b*lo≤u+v*lo) (hhi : a+b*hi≤u+v*hi) :
    a+b*z≤u+v*z := by
  rcases le_total b v with h|h
  · have H := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h)
    nlinarith only [hlo,H]
  · have H := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)
    nlinarith only [hhi,H]

end JSP000299
