import JSP000299.Certificates.CentralBase0Closure
import JSP000299.LevParameterExtract

open Filter Topology
open scoped Classical

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem lev_rank_one_of_finite_density (P : Finset ℕ) {a b : ℕ}
    (hP : P⊆Finset.Icc a b) (ha : a∈P) (hb : b∈P) (hab : a<b)
    (hdense : b-a+4 < 2*P.card) :
    3≤P.card ∧ JSP000299.levStep P a=1 ∧ JSP000299.levKappa P a b=1 := by
  have hp : 3≤P.card := by omega
  obtain ⟨hg,hk,hprod⟩ := JSP000299.lev_step_kappa_product_le P hP ha hb hab hp
  let g := JSP000299.levStep P a
  let κ := JSP000299.levKappa P a b
  change 0<g at hg
  change 0<κ at hk
  change g*κ*(P.card-2) ≤ b-a at hprod
  have hsmall : g*κ ≤ 1 := by
    by_contra! hn
    have hn' : 2≤g*κ := by omega
    have hh := (Nat.mul_le_mul_right (P.card-2) hn').trans hprod
    omega
  have hgg : g≤g*κ := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left g (show 1≤κ by omega))
  have hkk : κ≤g*κ := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right κ (show 1≤g by omega))
  exact ⟨hp, by change g=1; omega, by change κ=1; omega⟩

noncomputable def centralEarlyWindow (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ)
    (a : ℕ→ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc (a i) (centralEarlyCap scale a i)).filter (· ∈ S i)

structure CentralEarlyRankOne (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ)
    (F : ℝ→ℝ) (a m : ℕ→ℕ) (A : ℝ) : Prop where
  mass : Tendsto (fun i => ((centralEarlyWindow S scale a i).card:ℝ)/scale i) atTop
    (𝓝 (F (C₀-3*A)))
  finite : ∀ᶠ i in atTop,
    let P := centralEarlyWindow S scale a i
    P⊆Finset.Icc (a i) (m i) ∧ a i∈P ∧ m i∈P ∧ a i<m i ∧ 3≤P.card ∧
    JSP000299.levStep P (a i)=1 ∧ JSP000299.levKappa P (a i) (m i)=1

/-- Fixed real density slack force the actual integer step and anti-density
to equal one eventually; it is not an assumption about a floor limit. -/
theorem centralEarlyRankOne_of_density
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m : ℕ→ℕ) {A M : ℝ}
    (hA : 0<A) (hAM : A<M) (hAup : 3*A<C₀)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hamem : ∀ᶠ k in atTop, a k∈S k) (hmmem : ∀ᶠ k in atTop, m k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hslack : M-A < 2*F (C₀-3*A)) : CentralEarlyRankOne S scale F a m A := by
  let E := centralEarlyCap scale a
  let P := centralEarlyWindow S scale a
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hap : ∀ᶠ k in atTop, 0<a k := by
    filter_upwards [ha.eventually (lt_mem_nhds hA)] with k hk
    by_contra! hzero
    have hz : a k=0 := by omega
    simpa only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] using hk
  have hamlt : ∀ᶠ k in atTop, a k<m k := by
    filter_upwards [ha.eventually_lt hm hAM,hpos] with k hk hpk
    exact_mod_cast (div_lt_div_iff_of_pos_right hpk).1 hk
  have hEa : ∀ᶠ k in atTop, a k≤E k := by
    filter_upwards [hamlt,hmax] with k hk hmk
    exact hk.le.trans hmk.1
  have hE : Tendsto (fun k => (E k:ℝ)/scale k) atTop (𝓝 (C₀-3*A)) :=
    tendsto_integer_earlyCap a p.scaleTop (by norm_num) hAup ha
  have hza := realized_prefix_vanish_to_least p a hmin ha A le_rfl
  have hmass := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p a E hap hEa ha hE
  rw [hza,sub_zero] at hmass
  have hPmass : Tendsto (fun k => ((P k).card:ℝ)/scale k) atTop (𝓝 (F (C₀-3*A))) :=
    hmass
  have hinv : Tendsto (fun k => 1/scale k) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hsmall : Tendsto (fun k => 4/scale k) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_one_div,mul_zero] using hinv.const_mul (4:ℝ)
  have hspan := (hm.sub ha).add hsmall
  rw [add_zero] at hspan
  have hdense := hspan.eventually_lt (hPmass.const_mul (2:ℝ)) hslack
  refine ⟨hPmass,?_⟩
  filter_upwards [hamlt,hamem,hmmem,hmax,hpos,hdense] with k hlt hak hmk hmaxk hpk hd
  have hPsub : P k⊆Finset.Icc (a k) (m k) := by
    intro x hx
    obtain ⟨hxI,hxs⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0,hx1⟩ := Finset.mem_Icc.mp hxI
    exact Finset.mem_Icc.mpr ⟨hx0,hmaxk.2 x hxs hx1⟩
  have hAP : a k∈P k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨le_rfl,hlt.le.trans hmaxk.1⟩,hak⟩
  have hMP : m k∈P k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlt.le,hmaxk.1⟩,hmk⟩
  have hdn : m k-a k+4 < 2*(P k).card := by
    have hR : (((m k-a k+4 : ℕ):ℝ)/scale k) < ((2*(P k).card : ℕ):ℝ)/scale k := by
      rw [Nat.cast_add,Nat.cast_sub hlt.le,Nat.cast_mul,Nat.cast_ofNat,add_div,sub_div,mul_div_assoc]
      exact hd
    exact_mod_cast (div_lt_div_iff_of_pos_right hpk).1 hR
  obtain ⟨hcard,hg,hκ⟩ := lev_rank_one_of_finite_density (P k) hPsub hAP hMP hlt hdn
  exact ⟨hPsub,hAP,hMP,hlt,hcard,hg,hκ⟩

/-- True rank-one early folds with any actual shift. The shift has the correct
class automatically, but still must be physically selected and below n. -/
theorem central_rank_one_open_band
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n w : ℕ→ℕ)
    (h : ℕ) (hh : 2≤h) {A M W : ℝ}
    (r : CentralEarlyRankOne S scale F a m A)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hW : Tendsto (fun k => (w k:ℝ)/scale k) atTop (𝓝 W))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hWN : W<N₀)
    (hwmem : ∀ᶠ k in atTop, w k∈S k) (hn : ∀ᶠ k in atTop, n k∉S k) :
    let D := 2*(M-A-F (C₀-3*A))
    N₀ ≤ W+(h:ℝ)*A+D ∨ W+(h:ℝ)*M-D ≤ N₀ := by
  have hw_lt : ∀ᶠ k in atTop, w k<n k := by
    filter_upwards [hW.eventually_lt hN hWN,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with k hk hpk
    exact_mod_cast (div_lt_div_iff_of_pos_right hpk).1 hk
  have hphys : ∀ᶠ k in atTop, JSP000299.PhysicalLevInput (S k)
      (centralEarlyWindow S scale a k) (a k) (m k) h (n k) (w k) 1 1 := by
    filter_upwards [r.finite, hwmem, hw_lt] with k hk hwk hwk_lt
    rcases hk with ⟨hP,haP,hmP,ham,hcard,hg,hκ⟩
    have hk : ((m k-a k)/1-1)/((centralEarlyWindow S scale a k).card-2) = 1 := by
      simpa only [JSP000299.levKappa,hg] using hκ
    exact ⟨hP,haP,hmP,ham,fun x hx => (Finset.mem_filter.mp hx).2,
      hcard,hwk,hwk_lt.le,hg,hk,by norm_num⟩
  have hh' : 2*1≤h := by omega
  have H := JSP000299.lev_limit_excludes_open_physical_band S
    (centralEarlyWindow S scale a) a m n w scale h 1 1 hh' p.scaleTop ha hm hN hW r.mass hphys hn
  norm_num at H
  dsimp only
  have eq : 2*(M-A)-2*F (C₀-3*A) = 2*(M-A-F (C₀-3*A)) := by ring
  simp only [eq] at H
  rcases H with H|H
  · exact Or.inl H
  · exact Or.inr (by linarith only [H])

end JSP000299.Certificates
