import JSP000299.Certificates.CentralRankOne
import Mathlib.Tactic

namespace JSP000299.Certificates

open Filter Topology

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem CentralEarlyRankOne.on_subsequence
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ} {a m : ℕ→ℕ}
    {A : ℝ} (r : CentralEarlyRankOne S scale F a m A) {φ : ℕ→ℕ}
    (hφ : StrictMono φ) :
    CentralEarlyRankOne (S ∘ φ) (scale ∘ φ) F (a ∘ φ) (m ∘ φ) A :=
  ⟨r.mass.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually r.finite⟩

/-- The two oriented folds in the true low sparse region at 37/84. The
lower-bound orientation of 9P and the upper-bound orientation of 10P are
decided numerically, using the same actual early prefix and endpoints. -/
theorem central_sparse_oriented_mass
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (r : CentralEarlyRankOne S scale F a m A)
    (hAhi : A≤136/144) (hMlo : 1≤M) (hMhi : M≤150/144)
    (hew : 1-A < F (C₀-3*A))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hn : ∀ᶠ k in atTop, n k∉S k) :
    F (C₀-3*A) ≤ min ((N₀-2*A-7*M)/2) (4*A+M-N₀/2) := by
  have W0 : Tendsto (fun k : ℕ => ((0:ℕ):ℝ)/scale k) atTop (𝓝 (0:ℝ)) := by
    simp
  have mem0 : ∀ᶠ k in atTop, (0:ℕ)∈S k :=
    Eventually.of_forall (fun k => (S k).zero_mem)
  have h9 := central_rank_one_open_band p a m n (fun _ => 0) 9 (by decide)
    r ha hm W0 hN (by norm_num) mem0 hn
  have h10 := central_rank_one_open_band p a m n (fun _ => 0) 10 (by decide)
    r ha hm W0 hN (by norm_num) mem0 hn
  norm_num at h9 h10
  have hw : 0≤F (C₀-3*A) := by linarith only [hew,hAhi]
  have h9left : 9*A+2*(M-A-F (C₀-3*A))<N₀ := by
    linarith only [hAhi,hMhi,hw]
  have h10right : N₀<10*M-2*(M-A-F (C₀-3*A)) := by
    linarith only [hMlo,hew]
  apply le_min
  · rcases h9 with h9|h9
    · exfalso; linarith only [h9,h9left]
    · linarith only [h9]
  · rcases h10 with h10|h10
    · linarith only [h10]
    · exfalso; linarith only [h10,h10right]

/-- The true sparse Lev masking interval with a real selectable third point.
Trimming a positive-mass interval before selecting the point makes the
forbidden physical band strict, without ruling out its integer endpoints. -/
theorem central_sparse_profile_gap
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ)
    (h r₀ k₀ k : ℕ) (hh : 2≤h) (hk : 0<k) {A M : ℝ}
    (hA : 0≤A)
    (r : CentralEarlyRankOne S scale F a m A)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hamem : ∀ᶠ k in atTop, a k∈S k) (hmmem : ∀ᶠ k in atTop, m k∈S k)
    (hn : ∀ᶠ k in atTop, n k∉S k)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t)
    (hD : 0≤2*(M-A-F (C₀-3*A)))
    (hleft : (N₀-(r₀:ℝ)*A-((k₀:ℝ)+(h:ℝ))*M+2*(M-A-F (C₀-3*A)))/(k:ℝ) ≤ s)
    (hright : t ≤ (N₀-((r₀:ℝ)+(h:ℝ))*A-(k₀:ℝ)*M-2*(M-A-F (C₀-3*A)))/(k:ℝ)) :
    F t=F s := by
  obtain ⟨hmono,_,hunit⟩ := realized_standard_prefix_bounds p
  by_contra hne
  have hig : F s<F t := lt_of_le_of_ne (hmono hst) (fun hEq => hne hEq.symm)
  let η := (F t-F s)/4
  have hη : 0<η := by dsimp [η]; linarith only [hig]
  have hwidth : s+η≤t-η := by
    have u := hunit s t hst
    dsimp [η] at *
    linarith only [hig,u]
  have hgap : F (s+η)<F (t-η) := by
    have hs' := hunit s (s+η) (by linarith only [hη])
    have ht' := hunit (t-η) t (by linarith only [hη])
    dsimp [η] at *
    linarith only [hs',ht',hig]
  obtain ⟨φ,hφ,b,B,hB,hbmem,hb⟩ := exists_realized_modulus_of_prefix_growth p
    (show 0≤s+η by linarith only [hs,hη]) hwidth hgap
  let W := (r₀:ℝ)*A+(k₀:ℝ)*M+(k:ℝ)*B
  let w (i : ℕ) := r₀*a (φ i)+k₀*m (φ i)+k*b i
  have kpos : 0<(k:ℝ) := by exact_mod_cast hk
  have hBb : (N₀-(r₀:ℝ)*A-((k₀:ℝ)+(h:ℝ))*M+2*(M-A-F (C₀-3*A)))/(k:ℝ) < B :=
    hleft.trans_lt (by have H := hB.1; linarith only [H,hη])
  have hBt : B < (N₀-((r₀:ℝ)+(h:ℝ))*A-(k₀:ℝ)*M-2*(M-A-F (C₀-3*A)))/(k:ℝ) :=
    (by have H := hB.2; linarith only [H,hη] : B<t).trans_le hright
  have hL' : N₀ < W+(h:ℝ)*M-2*(M-A-F (C₀-3*A)) := by
    have rB := (div_lt_iff₀ kpos).mp hBb
    dsimp [W]
    linarith only [rB,show ((k₀:ℝ)+(h:ℝ))*M=(k₀:ℝ)*M+(h:ℝ)*M by ring]
  have hR' : W+(h:ℝ)*A+2*(M-A-F (C₀-3*A))<N₀ := by
    have rB := (lt_div_iff₀ kpos).mp hBt
    dsimp [W]
    linarith only [rB,show ((r₀:ℝ)+(h:ℝ))*A=(r₀:ℝ)*A+(h:ℝ)*A by ring]
  have hWN : W<N₀ := by
    have hp : 0≤(h:ℝ)*A := mul_nonneg (Nat.cast_nonneg _) hA
    linarith only [hR',hD,hp]
  have hφ' := hφ.tendsto_atTop
  have hw : Tendsto (fun i => (w i:ℝ)/scale (φ i)) atTop (𝓝 W) := by
    simpa only [w,W,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,Function.comp_apply] using
      (((ha.comp hφ').const_mul (r₀:ℝ)).add ((hm.comp hφ').const_mul (k₀:ℝ))).add
        (hb.const_mul (k:ℝ))
  have hwmem : ∀ᶠ i in atTop, w i∈S (φ i) := by
    filter_upwards [hφ'.eventually hamem,hφ'.eventually hmmem,hbmem] with i hi1 hi2 hi3
    simpa only [w,Nat.nsmul_eq_mul] using
      (S (φ i)).add_mem ((S (φ i)).add_mem ((S (φ i)).nsmul_mem hi1 r₀)
        ((S (φ i)).nsmul_mem hi2 k₀)) ((S (φ i)).nsmul_mem hi3 k)
  have H := central_rank_one_open_band (RealizedPrefixLimit_on_subsequence p hφ)
    (a ∘ φ) (m ∘ φ) (n ∘ φ) w h hh (r.on_subsequence hφ)
    (ha.comp hφ') (hm.comp hφ') hw (hN.comp hφ') hWN hwmem (hφ'.eventually hn)
  dsimp only at H
  rcases H with H|H
  · exact (not_le_of_gt hR') H
  · exact (not_le_of_gt hL') H

/-- In the low sparse boxes the validated early mass already forces true
finite rank one. This also gives both directed-fold mass bounds and the
nonnegative true endpoint loss used in the masking intervals. -/
theorem central_sparse_rankOne_from_excess
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (haL : C₀/5≤A) (haR : A≤136/144) (hmL : 1≤M) (hmR : M≤150/144)
    (hex : 1<F C₀)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hn : ∀ᶠ k in atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hamem : ∀ᶠ k in atTop, a k∈S k) (hmmem : ∀ᶠ k in atTop, m k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k) :
    CentralEarlyRankOne S scale F a m A ∧
    F (C₀-3*A) ≤ min ((N₀-2*A-7*M)/2) (4*A+M-N₀/2) ∧
    0≤2*(M-A-F (C₀-3*A)) ∧ 97/105 < A ∧ M < 22/21 := by
  have hA : 0<A := by linarith only [haL]
  have hAM : A<M := by linarith only [haR,hmL]
  have hC3 : 3*A<C₀ := by linarith only [haR]
  have hmod := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hA hn hdeep hamem hN ha
  have hew := centralEarlyMass haL (by linarith only [haR]) hmod hex
  have r := centralEarlyRankOne_of_density p a m hA hAM hC3 ha hm hamem hmmem hmin hmax
    (by linarith only [haR,hmR,hew])
  have horient := central_sparse_oriented_mass p a m n r haR hmL hmR hew ha hm hN hn
  have hE := tendsto_integer_earlyCap a p.scaleTop (by norm_num : (0:ℝ)≤C₀) hC3 ha
  have hME : M≤C₀-3*A := by
    apply le_of_tendsto_of_tendsto hm hE
    filter_upwards [hmax,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with k hk hpk
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk.1) hpk.le
  have hPlateau := realized_prefix_plateau_of_earlyMax p m (centralEarlyCap scale a) hm hE hmax
    (by linarith only [hmL] : 0≤M) (le_rfl : M≤M) hME (le_rfl : C₀-3*A≤C₀-3*A)
  have hFA := realized_prefix_vanish_to_least p a hmin ha A le_rfl
  have hSpan := (realized_standard_prefix_bounds p).2.2 A M hAM.le
  have hmSmall : M < 22/21 := by
    have h := horient.trans (min_le_left _ _)
    linarith only [hew,h]
  have haBig : 97/105 < A := by
    have h := horient.trans (min_le_right _ _)
    linarith only [hew,h,hmSmall]
  exact ⟨r,horient,by linarith only [hFA,hSpan,hPlateau],haBig,hmSmall⟩

end JSP000299.Certificates
