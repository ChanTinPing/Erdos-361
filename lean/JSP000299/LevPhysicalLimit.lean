import JSP000299.LevPhysicalBand
import JSP000299.SemigroupWindowLimit

open Filter Topology
open scoped Classical

namespace JSP000299

/-- The physical integer offset uses A's real endpoints: multiplying by the
true step cancels the normalizing division in the span, with no rounding
loss. The cardinality term still records the exact integer minus two. -/
theorem lev_physical_offset_eq (P : Finset ℕ) {a b g κ : ℕ} (hab : a ≤ b) (hb : b ∈ P)
    (hg : levStep P a = g) (hκ : ((b-a)/g - 1)/(P.card-2) = κ) :
    (g : ℤ) * levLeftOffset P a b =
      (κ : ℤ)*(2*((b : ℤ)-(a : ℤ))-((κ : ℤ)+1)*(g : ℤ)*((P.card-2 : ℕ) : ℤ)-2*(g : ℤ)) := by
  have hgd : g ∣ b-a := by
    rw [← hg]
    exact Finset.gcd_dvd hb
  have hspanNat : g*((b-a)/g)=b-a := Nat.mul_div_cancel' hgd
  have hspan : (g : ℤ)*(((b-a)/g : ℕ) : ℤ)=(b : ℤ)-(a : ℤ) := by
    rw [← Nat.cast_mul, hspanNat, Nat.cast_sub hab]
  simp only [levLeftOffset, hg, hκ]
  calc
    _ = (κ : ℤ)*(2*((g : ℤ)*(((b-a)/g : ℕ) : ℤ)) -
        ((κ : ℤ)+1)*(g : ℤ)*((P.card-2 : ℕ) : ℤ)-2*(g : ℤ)) := by ring
    _ = _ := by rw [hspan]

/-- A concrete finite Lev source. Fixing the actual step and anti-density
allows passing physical endpoints directly to a subsequential limit. -/
structure PhysicalLevInput (S : AddSubmonoid ℕ) (P : Finset ℕ)
    (a b h n w g κ : ℕ) : Prop where
  bounds : P ⊆ Finset.Icc a b
  min_mem : a ∈ P
  max_mem : b ∈ P
  increasing : a < b
  inSemigroup : ∀ x ∈ P, x ∈ S
  three : 3 ≤ P.card
  shift_mem : w ∈ S
  shift_le_target : w ≤ n
  step : levStep P a = g
  antiDensity : ((b-a)/g - 1)/(P.card-2) = κ
  correctClass : (g : ℤ) ∣ (n : ℤ)-(w : ℤ)-(h : ℤ)*a

/-- If an actual forbidden target lies strictly inside the real limiting
physical Lev band, then it would eventually lie in the exact finite bands.
Equality at a limiting endpoint is deliberately not excluded. The formula
uses absolute physical normalization; the shift and the residue-class
condition must both belong to the same genuine finite source. -/
theorem lev_limit_excludes_open_physical_band
    (S : ℕ → AddSubmonoid ℕ) (P : ℕ → Finset ℕ)
    (a b n w : ℕ → ℕ) (scale : ℕ → ℝ) (h g κ : ℕ) (hfold : 2*κ ≤ h)
    {A B N W p : ℝ} (hscale : Tendsto scale atTop atTop)
    (hA : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i : ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (hW : Tendsto (fun i => (w i : ℝ)/scale i) atTop (𝓝 W))
    (hP : Tendsto (fun i => ((P i).card : ℝ)/scale i) atTop (𝓝 p))
    (hsource : ∀ᶠ i in atTop, PhysicalLevInput (S i) (P i) (a i) (b i) h (n i) (w i) g κ)
    (homit : ∀ᶠ i in atTop, n i ∉ S i) :
    let D : ℝ := (κ : ℝ)*(2*(B-A)-((κ : ℝ)+1)*(g : ℝ)*p)
    N ≤ W+(h : ℝ)*A+D ∨ W+(h : ℝ)*B-D ≤ N := by
  dsimp only
  let D : ℝ := (κ : ℝ)*(2*(B-A)-((κ : ℝ)+1)*(g : ℝ)*p)
  let d (i : ℕ) : ℝ := (g : ℝ) * (levLeftOffset (P i) (a i) (b i) : ℝ)
  let G : ℝ := ((κ : ℝ)+1) * (g : ℝ)
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
  have hD : Tendsto (fun i => d i / scale i) atTop (𝓝 D) := by
    have H := (((hB.sub hA).const_mul 2).sub (hP.const_mul G)).add
      (hinv.const_mul (2*(G-(g : ℝ))))
    have H' := H.const_mul (κ : ℝ)
    simp only [mul_zero, add_zero] at H'
    apply H'.congr'
    filter_upwards [hsource] with i hi
    have hInt := lev_physical_offset_eq (P i) hi.increasing.le hi.max_mem hi.step hi.antiDensity
    have hReal :
        d i = (κ : ℝ)*(2*((b i : ℝ)-(a i : ℝ)) -
          ((κ : ℝ)+1)*(g : ℝ)*(((P i).card-2 : ℕ) : ℝ)-2*(g : ℝ)) := by
      have HC := congrArg (fun x : ℤ => (x : ℝ)) hInt
      push_cast at HC
      exact HC
    have hcard : (((P i).card-2 : ℕ) : ℝ) = ((P i).card : ℝ)-2 := by
      rw [Nat.cast_sub (show 2 ≤ (P i).card by have H := hi.three; omega), Nat.cast_ofNat]
    rw [hReal,hcard]
    dsimp only [G]
    ring
  by_contra! hbad
  change W+(h : ℝ)*A+D < N ∧ N < W+(h : ℝ)*B-D at hbad
  have hleft := Filter.Tendsto.eventually_lt ((hW.add (hA.const_mul (h:ℝ))).add hD) hN hbad.1
  have hright := Filter.Tendsto.eventually_lt hN ((hW.add (hB.const_mul (h:ℝ))).sub hD) hbad.2
  have hpos := hscale.eventually (eventually_gt_atTop (0:ℝ))
  have hall : ∀ᶠ i in atTop,
      PhysicalLevInput (S i) (P i) (a i) (b i) h (n i) (w i) g κ ∧ n i ∉ S i ∧
        (w i : ℝ)/scale i + (h : ℝ)*((a i : ℝ)/scale i) + d i/scale i < (n i : ℝ)/scale i ∧
        (n i : ℝ)/scale i < (w i : ℝ)/scale i + (h : ℝ)*((b i : ℝ)/scale i) - d i/scale i ∧
        0 < scale i := by
    filter_upwards [hsource,homit,hleft,hright,hpos] with i hi hn hl hr hs
    exact ⟨hi,hn,hl,hr,hs⟩
  obtain ⟨i, hi, hni, hli, hri, hsi⟩ := hall.exists
  have hLeftR : (w i : ℝ)+(h : ℝ)*a i+d i ≤ (n i : ℝ) := by
    apply (div_le_div_iff_of_pos_right hsi).mp
    simpa only [add_div, mul_div_assoc] using hli.le
  have hRightR : (n i : ℝ) ≤ (w i : ℝ)+(h : ℝ)*b i-d i := by
    apply (div_le_div_iff_of_pos_right hsi).mp
    simpa only [sub_div, add_div, mul_div_assoc] using hri.le
  change (w i : ℝ)+(h : ℝ)*a i+(g : ℝ)*(levLeftOffset (P i) (a i) (b i) : ℝ) ≤ _ at hLeftR
  change _ ≤ (w i : ℝ)+(h : ℝ)*b i-(g : ℝ)*(levLeftOffset (P i) (a i) (b i) : ℝ) at hRightR
  have hLeftZ : (w i : ℤ)+(h : ℤ)*a i+(g : ℤ)*levLeftOffset (P i) (a i) (b i) ≤ (n i : ℤ) := by
    exact_mod_cast hLeftR
  have hRightZ : (n i : ℤ) ≤ (w i : ℤ)+(h : ℤ)*b i-(g : ℤ)*levLeftOffset (P i) (a i) (b i) := by
    exact_mod_cast hRightR
  apply hni
  refine lev_physical_band_forces_semigroup_mem (S i) (P i) (h:=h) hi.bounds hi.min_mem hi.max_mem
    hi.increasing hi.inSemigroup hi.three hi.shift_mem hi.shift_le_target ?_ ?_ ?_
  · rwa [hi.step, hi.antiDensity]
  · simpa only [hi.step] using hi.correctClass
  · rw [hi.step]
    exact Finset.mem_Icc.mpr ⟨hLeftZ,hRightZ⟩

/-- Profile-facing form: a genuine chosen starting set is the semigroup inside
a moving closed interval. Its limiting cardinality is supplied by the true
prefix profile, while the band endpoints use the actual minimum and maximum
of that starting set. The interval endpoints need not themselves be selected. -/
theorem lev_limit_excludes_open_profile_window
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (x y a b n w : ℕ → ℕ)
    (h g κ : ℕ) (hfold : 2*κ ≤ h)
    {X Y A B N W : ℝ}
    (hX : Tendsto (fun i => (x i : ℝ)/scale i) atTop (𝓝 X))
    (hY : Tendsto (fun i => (y i : ℝ)/scale i) atTop (𝓝 Y))
    (hA : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i : ℝ)/scale i) atTop (𝓝 B))
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (hW : Tendsto (fun i => (w i : ℝ)/scale i) atTop (𝓝 W))
    (hx : ∀ᶠ i in atTop, 0 < x i) (hxy : ∀ᶠ i in atTop, x i ≤ y i)
    (hsource : ∀ᶠ i in atTop, PhysicalLevInput (S i)
      ((Finset.Icc (x i) (y i)).filter (· ∈ S i)) (a i) (b i) h (n i) (w i) g κ)
    (homit : ∀ᶠ i in atTop, n i ∉ S i) :
    let D : ℝ := (κ : ℝ)*(2*(B-A)-((κ : ℝ)+1)*(g : ℝ)*(F Y-F X))
    N ≤ W+(h : ℝ)*A+D ∨ W+(h : ℝ)*B-D ≤ N := by
  exact lev_limit_excludes_open_physical_band S (fun i => (Finset.Icc (x i) (y i)).filter (· ∈ S i))
    a b n w scale h g κ hfold hp.scaleTop hA hB hN hW
    (tendsto_semigroup_closedWindow_of_prefixLimit hp x y hx hxy hX hY) hsource homit

end JSP000299
