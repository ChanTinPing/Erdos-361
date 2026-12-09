import JSP000299.Certificates.SixLayerCore
import JSP000299.LevSelectedWindowLimit
import JSP000299.LevProfileExtract

open Filter Topology
open scoped Classical

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def sixForbiddenLo (A : ℝ) (g j k : ℕ) : ℝ :=
  (N₀-(j:ℝ)*(A+(g:ℝ)*sixMassFloor A))/(k:ℝ)
noncomputable def sixForbiddenHi (A : ℝ) (g j k : ℕ) : ℝ :=
  (N₀-(j:ℝ)*A-2*sixSpanUpper A g (if g=1 then 13 else 12)+2*(g:ℝ)*sixMassFloor A)/(k:ℝ)

private theorem six_parity_sum {j k x a q : ℕ} (hx : x%2=q) (ha : a%2=1)
    (h : (k*q+j)%2=0) : 2∣k*x+j*a := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod (k*x) (j*a) 2,
    Nat.mul_mod k x 2, Nat.mul_mod j a 2, hx, ha]
  have hq : q<2 := hx ▸ Nat.mod_lt x (by decide)
  have e := Nat.mul_mod k q 2
  rw [Nat.mod_eq_of_lt hq] at e
  rw [←e]
  simpa only [Nat.mul_one,Nat.mod_mod,Nat.add_mod_mod,Nat.mod_add_mod] using h

structure SixForbiddenProfile (S : ℕ→AddSubmonoid ℕ) (r : ℕ→ℝ) (F : ℝ→ℝ)
    (A : ℝ) (g : ℕ) : Prop where
  step : g=1 ∨ (g=2 ∧ A≤133/198)
  early : F (sixEarlyThreshold A) ≤ sixSpanUpper A g (if g=1 then 13 else 12)/(g:ℝ)
  forbidden : ∀ (j k q : ℕ), 2≤j → 0<k → (g=1 ∨ (k*q+j)%2=0) →
    ∀ {U V : ℝ}, 0≤U → U≤V → sixForbiddenLo A g j k<U → V<sixForbiddenHi A g j k →
    ∀ᶠ i in atTop, ∀ x, ⌊U*r i⌋₊≤x → x≤⌊V*r i⌋₊ → x∈S i → x%2=q → False

/-- Work on one stabilized physical section; the forbidden windows use
the very same actual subsequence and congruence, not unrelated profiles. -/
theorem six_forbidden_of_section
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    {P : ℕ→Finset ℕ} (p : JSP000299.RealizedPrefixLimit S r F)
    (a b n : ℕ→ℕ) {A M : ℝ} {g κ : ℕ} (odd : Bool)
    (haLo : 2/3≤A) (haHi : A≤37/54) (hW : sixMassFloor A<F (sixEarlyThreshold A))
    (hSpan : M-A≤C₀-6*A) (hRank : (g:ℝ)*(κ:ℝ)*F (sixEarlyThreshold A)≤M-A)
    (hg : 0<g) (hk : 0<κ)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 M))
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hQ : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 (F (sixEarlyThreshold A))))
    (hs : ∀ᶠ i in atTop, JSP000299.LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (heN : ∀ᶠ i in atTop,2∣n i)
    (haPar : ∀ᶠ i in atTop, a i%2=if odd then 1 else 0) :
    SixForbiddenProfile S r F A g := by
  let W := sixMassFloor A
  let w := F (sixEarlyThreshold A)
  have hAp : 0<A := by linarith only [haLo]
  have hWp : 0<W := by unfold W sixMassFloor; linarith only [haHi]
  have hwp : 0<w := hWp.trans hW
  have hg₂ : g=1 ∨ g=2 := by
    have hSmall : M-A<3*w := by unfold sixMassFloor at hW; linarith only [hSpan,hW,haLo]
    have H : g*κ<3 := by
      by_contra! hc
      have hc' : (3:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hc
      linarith only [hSmall,hRank,mul_le_mul_of_nonneg_right hc' hwp.le]
    have h := Nat.le_mul_of_pos_right g hk
    omega
  have hf (j : ℕ) (hj : 2*κ≤j) (hpar : g=1 ∨ odd=false ∨ j%2=0) :
      N₀≤(j:ℝ)*A+(κ:ℝ)*(2*(M-A)-((κ:ℝ)+1)*(g:ℝ)*w) ∨
      (j:ℝ)*M-(κ:ℝ)*(2*(M-A)-((κ:ℝ)+1)*(g:ℝ)*w)≤N₀ := by
    have hsource : ∀ᶠ i in atTop, JSP000299.PhysicalLevInput (S i) (P i) (a i) (b i) j (n i) 0 g κ := by
      filter_upwards [hs,heN,haPar] with i hi hen hap
      refine ⟨hi.bounds,hi.min_mem,hi.max_mem,hi.increasing,hi.included,
        hi.three,(S i).zero_mem,Nat.zero_le _,hi.step,?_,?_⟩
      · simpa only [JSP000299.levKappa,hi.step] using hi.antiDensity
      · rcases hg₂ with hg1|hg2
        · rw [hg1]; norm_num
        rw [hg2] at hpar ⊢
        simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
        have hmul : 2∣j*a i := by
          rcases hpar with hm|ho|hj
          · omega
          · rw [ho] at hap
            have hE : 2∣a i := Nat.dvd_iff_mod_eq_zero.2 hap
            exact dvd_mul_of_dvd_right hE j
          · exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.2 hj) (a i)
        have hmulZ : (2:ℤ)∣((j*a i:ℕ):ℤ) := by exact_mod_cast hmul
        exact dvd_sub (by exact_mod_cast hen) (by simpa only [Nat.cast_mul] using hmulZ)
    have hZ : Tendsto (fun i => ((0:ℕ):ℝ)/r i) atTop (𝓝 (0:ℝ)) := by simp
    simpa only [zero_add] using JSP000299.lev_limit_excludes_open_physical_band
      S P a b n (fun _ => 0) r j g κ hj p.scaleTop hA hB hN hZ hQ hsource hn
  obtain ⟨hκ,hCases⟩ := sixLayer_orientation haLo haHi hW hSpan hRank hg hk odd hf
  subst κ
  have hGw : (g:ℝ)*w≤M-A := by simpa only [Nat.cast_one,mul_one] using hRank
  have hU : M-A≤sixSpanUpper A g (if g=1 then 13 else 12) := by
    rcases hCases with ⟨h,hs⟩|⟨h,_,_,hs⟩ <;> simpa [h] using hs
  have hmodes : g=1 ∨ (g=2 ∧ odd=true ∧ A≤133/198) :=
    hCases.elim (fun h => Or.inl h.1) (fun h => Or.inr ⟨h.1,h.2.1,h.2.2.1⟩)
  refine ⟨hmodes.elim Or.inl (fun h => Or.inr ⟨h.1,h.2.2⟩),?_,?_⟩
  · have hgn : (0:ℝ)<g := by exact_mod_cast hg
    exact (le_div_iff₀ hgn).2 (by linarith only [hU,hGw])
  · intro j k q hj hk hqc U V hUp hUV hLeft hRight
    have hkp : 0<(k:ℝ) := by exact_mod_cast hk
    have hjR : (2:ℝ)≤j := by exact_mod_cast hj
    have hgR : (0:ℝ)≤g := by positivity
    let D := 2*(M-A)-2*(g:ℝ)*w
    have hD : 0≤D := by dsimp [D]; linarith only [hGw]
    have hWU : (g:ℝ)*W≤(g:ℝ)*w := mul_le_mul_of_nonneg_left hW.le hgR
    have h1 : (k:ℝ)*V+(j:ℝ)*A+D<N₀ := by
      have h := (lt_div_iff₀ hkp).1 hRight
      dsimp only [D]
      linarith only [h,hU,hWU]
    have h2 : N₀<(k:ℝ)*U+(j:ℝ)*M-D := by
      have h := (div_lt_iff₀ hkp).1 hLeft
      have hc := mul_le_mul_of_nonneg_left hGw (show 0≤(j:ℝ)-2 by linarith only [hjR])
      have hd := mul_le_mul_of_nonneg_left hWU (show 0≤(j:ℝ) by positivity)
      dsimp only [D]
      nlinarith only [h,hc,hd]
    have h3 : (k:ℝ)*V<N₀ := by
      have hp : 0≤(j:ℝ)*A := by positivity
      linarith only [h1,hD,hp]
    let u (i : ℕ) := ⌊U*r i⌋₊
    let v (i : ℕ) := ⌊V*r i⌋₊
    have hu := JSP000299.tendsto_floor_mul_div r p.scaleTop U hUp
    have hv := JSP000299.tendsto_floor_mul_div r p.scaleTop V (hUp.trans hUV)
    have H := JSP000299.lev_eventually_no_selected_residue_window a b n u v j k g 1
      (by simpa using hj) p.scaleTop hA hB hu hv hN hQ hs hn h3
      (by simpa [D,w,show (1:ℝ)+1=2 by norm_num] using h1)
      (by simpa [D,w,show (1:ℝ)+1=2 by norm_num] using h2)
    filter_upwards [H,heN,haPar] with i hi he ha
    intro x hx hu hv hxq
    apply hi x hx hu hv
    rcases hmodes with h|⟨h,ho,_⟩
    · rw [h]; exact Int.one_dvd _
    rw [h] at hqc ⊢
    rw [ho] at ha
    have hh : (k*q+j)%2=0 := hqc.resolve_left (by decide)
    have H' := six_parity_sum hxq ha hh
    have p1 : (2:ℤ)∣(n i:ℤ) := by exact_mod_cast he
    have p2 : (2:ℤ)∣((k*x+j*a i:ℕ):ℤ) := by exact_mod_cast H'
    have H := dvd_sub p1 p2
    push_cast at H
    rwa [sub_sub] 

/-- Extract the true earliest support, including its actual finite
Lev parameters and the parity of the same true generator. -/
theorem sixLayer_forbidden_from_excess
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ}
    (hLo : 2/3≤A) (hHi : A≤37/54) (hEx : 1<F C₀)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (hactual : ∀ᶠ i in atTop,0<a i ∧ a i∈S i ∧ ∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    ∃ (φ : ℕ→ℕ) (g : ℕ), StrictMono φ ∧ SixForbiddenProfile (S ∘ φ) (r ∘ φ) F A g := by
  have hP : 0<A := by linarith only [hLo]
  have hz := realized_prefix_vanish_to_least p a (hactual.mono (fun _ h => h.2.2)) hA
  have hmod := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hP hn hd
    (hactual.mono (fun _ h => h.2.1)) hN hA
  have hW := sixLayer_early_mass hLo hHi hmod hEx
  let E := sixEarlyThreshold A
  have hWp : 0<sixMassFloor A := by unfold sixMassFloor; linarith only [hHi]
  have he : F A<F E := by rw [hz A le_rfl]; exact hWp.trans hW
  have hAE : A<E := by
    by_contra! h
    rw [hz E h,hz A le_rfl] at he
    exact (lt_irrefl _ he)
  obtain ⟨φ,b,B,g,κ,hφ,hB,hg,hκ,hspan,hbl,hsrc⟩ :=
    JSP000299.exists_realized_lev_profile_section p a hactual hA hP hAE he
  let S' := S ∘ φ
  let r' := r ∘ φ
  let a' := a ∘ φ
  let n' := n ∘ φ
  let v (i : ℕ) := ⌊E*r' i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  have hT := hφ.tendsto_atTop
  have p' : JSP000299.RealizedPrefixLimit S' r' F := RealizedPrefixLimit_on_subsequence p hφ
  have ha' : Tendsto (fun i => (a' i:ℝ)/r' i) atTop (𝓝 A) := hA.comp hT
  have hv := JSP000299.tendsto_floor_mul_div r' p'.scaleTop E (hP.trans hAE).le
  have haa : ∀ᶠ i in atTop, 0<a' i := hT.eventually (hactual.mono fun _ h => h.1)
  have hav : ∀ᶠ i in atTop,a' i≤v i := by
    filter_upwards [ha'.eventually_lt hv hAE,p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hh
    exact_mod_cast ((div_lt_div_iff_of_pos_right hh).1 hi).le
  have hmass := JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p' a' v haa hav ha' hv
  rw [hz A le_rfl,sub_zero] at hmass hspan
  have hspan' : B-A≤C₀-6*A := by unfold E sixEarlyThreshold at hB; linarith only [hB]
  have hpar : ∃ (ψ : ℕ→ℕ) (odd : Bool),
      StrictMono ψ ∧ ∀ᶠ i in atTop, a' (ψ i)%2=if odd then 1 else 0 := by
    by_cases h : ∀ᶠ i in atTop,a' i%2=0
    · exact ⟨id,false,strictMono_id,h⟩
    obtain ⟨ψ,hψ,H⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    exact ⟨ψ,true,hψ,Eventually.of_forall (fun i => by have hh := H i; change a' (ψ i)%2=1; omega)⟩
  obtain ⟨ψ,odd,hψ,hodd⟩ := hpar
  let p'' := RealizedPrefixLimit_on_subsequence p' hψ
  have H := hψ.tendsto_atTop
  have hJ := hT.comp H
  refine ⟨φ ∘ ψ,g,hφ.comp hψ,?_⟩
  exact six_forbidden_of_section (P:=P ∘ ψ) p'' (a' ∘ ψ) (b ∘ ψ) (n' ∘ ψ)
    odd hLo hHi hW hspan' hspan hg hκ (ha'.comp H) (hbl.comp H) (hN.comp hJ) (hmass.comp H)
    (H.eventually hsrc) (hJ.eventually hn) (hJ.eventually (hd 2 (by decide))) hodd

#print axioms sixLayer_forbidden_from_excess

end JSP000299.Certificates
