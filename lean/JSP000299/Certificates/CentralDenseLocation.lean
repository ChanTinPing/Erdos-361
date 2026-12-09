import JSP000299.Certificates.CentralSparseLevGeometry

open Filter Topology

namespace JSP000299.Certificates

namespace CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)
local notation "a⋆" => ((14 : ℝ)/15)
local notation "m⋆" => ((28 : ℝ)/27)
local notation "w⋆" => ((14 : ℝ)/135)

noncomputable def earlyHoles (A M w : ℝ) : ℝ := M-A-w

noncomputable def gapLo (j : ℕ) (M D : ℝ) : ℝ := N₀-(j:ℝ)*M+2*D
noncomputable def gapHi (j : ℕ) (A D : ℝ) : ℝ := N₀-(j:ℝ)*A-2*D

/-- The exact early endpoint and order constraints near the dense equality
construction. The two endpoint gaps are dictated by the 9th and 10th folds. -/
structure Location (A M w : ℝ) : Prop where
  holes_nonneg : 0≤earlyHoles A M w
  u_rank : 3*(earlyHoles A M w)/10≤A+(earlyHoles A M w)/2-a⋆
  v_rank : 5*(earlyHoles A M w)/18≤m⋆-(M-(earlyHoles A M w)/2)
  excess_budget : 0≤w⋆-w ∧ w⋆-w≤1/110
  hole_budget : earlyHoles A M w≤45*(w⋆-w)/26
  gap8_start : M≤gapLo 8 M (earlyHoles A M w)
  gap8_below_early_cut : gapLo 8 M (earlyHoles A M w)<C₀-3*A
  gap8_width : gapLo 8 M (earlyHoles A M w)<gapHi 8 A (earlyHoles A M w)
  second_order : gapHi 8 A (earlyHoles A M w)<gapLo 7 M (earlyHoles A M w)
  gap7_width : gapLo 7 M (earlyHoles A M w)<gapHi 7 A (earlyHoles A M w)
  third_order : gapHi 7 A (earlyHoles A M w)<gapLo 6 M (earlyHoles A M w)
  gap6_width : gapLo 6 M (earlyHoles A M w)<gapHi 6 A (earlyHoles A M w)
  fourth_order : gapHi 6 A (earlyHoles A M w)<C₀

/-- The low-only directed fold constraints force central localization and
the correct, strict order of all physical bands. -/
theorem location_of_directed {A M w : ℝ}
    (ha : A≤17/18) (hw : w⋆-1/110≤w)
    (hD : 0≤earlyHoles A M w)
    (h9 : 9*M-2*earlyHoles A M w≤N₀)
    (h10 : N₀≤10*A+2*earlyHoles A M w) :
    Location A M w := by
  let D := earlyHoles A M w
  let u := A+D/2-a⋆
  let v := m⋆-(M-D/2)
  have hD_eq : D=M-A-w := rfl
  have hu : 3*D/10≤u := by dsimp only [u]; linarith only [h10]
  have hv : 5*D/18≤v := by dsimp only [v]; linarith only [h9]
  have huv : u+v=w⋆-w := by dsimp only [u,v]; linarith only [hD_eq]
  have hd' : 0≤D := hD
  have hu0 : 0≤u := by linarith only [hu,hd']
  have hv0 : 0≤v := by linarith only [hv,hd']
  have hdL : 0≤10*A+2*D-N₀ := by linarith only [h10]
  have hdR : 0≤N₀+2*D-9*M := by linarith only [h9]
  have hw0 : 0<w := by linarith only [hw]
  have hAM : A<M := by linarith only [hD_eq,hd',hw0]
  refine ⟨hD,hu,hv,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [huv,hu0,hv0]
  · linarith only [hw]
  · linarith only [huv,hu,hv]
  all_goals simp only [gapLo,gapHi,Nat.cast_ofNat]
  · linarith only [h9]
  · dsimp only [v] at huv hv0
    linarith only [huv,hu0,hd',hw,ha]
  · linarith only [hD_eq,hd',hw0]
  · linarith only [hdL,hdR,hAM]
  · linarith only [hD_eq,hd',hw0]
  · linarith only [hdL,hdR,hAM]
  · linarith only [hD_eq,hd',hw0]
  · linarith only [hdL,ha]

/-- The actual limit has all its mass in the four closed bands; endpoint
mass is zero by unit density. The three Lev gaps are derived, not axioms. -/
theorem actual_four_bands
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (haL : C₀/5≤A) (haR : A≤17/18) (hmL : 1≤M) (hmR : M≤150/144)
    (hex : 1<F C₀) (hdense : w⋆-1/110≤F (C₀-3*A))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hamem : ∀ᶠ k in atTop, a k∈S k) (hmmem : ∀ᶠ k in atTop, m k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k) :
    let w := F (C₀-3*A)
    let D := earlyHoles A M w
    Location A M w ∧
      F C₀ = (F M-F A)+(F (gapLo 7 M D)-F (gapHi 8 A D))+
        (F (gapLo 6 M D)-F (gapHi 7 A D))+(F C₀-F (gapHi 6 A D)) := by
  let w := F (C₀-3*A)
  let D := earlyHoles A M w
  obtain ⟨rank,hbound,hD2,_,_⟩ := central_sparse_rankOne_from_excess p a m n haL
    (by linarith only [haR]) hmL hmR hex ha hm hN hn hdeep hamem hmmem hmin hmax
  have hD : 0≤D := by dsimp only [D,earlyHoles,w]; linarith only [hD2]
  have h9 : 9*M-2*D≤N₀ := by
    have H := hbound.trans (min_le_left _ _)
    dsimp only [D,earlyHoles,w]; linarith only [H]
  have h10 : N₀≤10*A+2*D := by
    have H := hbound.trans (min_le_right _ _)
    dsimp only [D,earlyHoles,w]; linarith only [H]
  have loc : Location A M w := location_of_directed haR hdense hD h9 h10
  have hA : 0≤A := by linarith only [haL]
  have hM : 0≤M := by linarith only [hmL]
  have h8 := loc.gap8_start
  have h6L : 0≤gapLo 6 M D :=
    hM.trans (h8.trans (loc.gap8_width.le.trans (loc.second_order.le.trans
      (loc.gap7_width.le.trans loc.third_order.le))))
  have h7L : 0≤gapLo 7 M D := hM.trans (h8.trans (loc.gap8_width.le.trans loc.second_order.le))
  have hg (j : ℕ) (hj : 2≤j) (hL : 0≤gapLo j M D)
      (hord : gapLo j M D≤gapHi j A D) : F (gapHi j A D)=F (gapLo j M D) := by
    apply central_sparse_profile_gap p a m n j 0 0 1 hj (by decide) hA rank
      ha hm hN hamem hmmem hn hL hord hD2
    · simp only [gapLo,Nat.cast_zero,zero_mul,sub_zero,zero_add,Nat.cast_one,div_one,D,earlyHoles,w] <;> try rfl
    · simp only [gapHi,Nat.cast_zero,zero_mul,sub_zero,add_zero,zero_add,Nat.cast_one,div_one,D,earlyHoles,w] <;> try rfl
  have E := tendsto_integer_earlyCap a p.scaleTop (by norm_num : (0:ℝ)≤C₀)
    (by linarith only [haR]) ha
  have hplateau := realized_prefix_plateau_of_earlyMax p m (centralEarlyCap scale a)
    hm E hmax hM le_rfl h8 loc.gap8_below_early_cut.le
  have hFA := realized_prefix_vanish_to_least p a hmin ha A le_rfl
  have hg8 := hg 8 (by decide) (hM.trans h8) loc.gap8_width.le
  have hg7 := hg 7 (by decide) h7L loc.gap7_width.le
  have hg6 := hg 6 (by decide) h6L loc.gap6_width.le
  refine ⟨loc,?_⟩
  change F C₀ = (F M-F A)+(F (gapLo 7 M D)-F (gapHi 8 A D))+
    (F (gapLo 6 M D)-F (gapHi 7 A D))+(F C₀-F (gapHi 6 A D))
  rw [hFA,hg8,hg7,hg6,hplateau]
  ring

end CentralDense
end JSP000299.Certificates
