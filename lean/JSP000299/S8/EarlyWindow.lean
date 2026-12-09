import JSP000299.S8.Base
import JSP000299.LevActualShiftObstruction
import JSP000299.LevSelectedShift

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

/-- An actual early semigroup window after extracting a subsequence on
which its endpoints and the two canonical integer Lev parameters coexist. -/
structure NormalizedEarlyProfile (F : ℝ→ℝ) (A N V w : ℝ) where
  S : ℕ→AddSubmonoid ℕ
  r : ℕ→ℝ
  n : ℕ→ℕ
  a : ℕ→ℕ
  b : ℕ→ℕ
  P : ℕ→Finset ℕ
  B : ℝ
  g : ℕ
  k : ℕ
  realized : RealizedPrefixLimit S r F
  noTarget : ∀ᶠ i in atTop,n i∉S i
  divTarget : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i
  minLimit : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)
  maxLimit : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B)
  targetLimit : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N)
  massLimit : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w)
  source : ∀ᶠ i in atTop,LevProfileSection (S i) (P i) (a i) (b i) g k
  stepPos : 0<g
  rankPos : 0<k
  max_cap : B≤V
  flat_max : F B=F V
  span : (g:ℝ)*(k:ℝ)*w≤B-A

theorem normalizedEarlyProfile_of_realized
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) {A N V : ℝ} (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hA0 : 0<A) (hAV : A<V) (hF : F A<F V) :
    Nonempty (NormalizedEarlyProfile F A N V (F V)) := by
  obtain ⟨φ,b,B,g,k,hφ,hBV,hg,hk,hspan,hB,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA hA0 hAV hF
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  let a₁ := a ∘ φ
  let n₁ := n ∘ φ
  let v (i : ℕ) := ⌊V*r₁ i⌋₊
  let P (i : ℕ) := (Finset.Icc (a₁ i) (v i)).filter (·∈S₁ i)
  have hφ' := hφ.tendsto_atTop
  have p₁ := RealizedPrefixLimit_on_subsequence p hφ
  have hA₁ : Tendsto (fun i => (a₁ i:ℝ)/r₁ i) atTop (𝓝 A) := hA.comp hφ'
  have hN₁ : Tendsto (fun i => (n₁ i:ℝ)/r₁ i) atTop (𝓝 N) := hN.comp hφ'
  have hv := tendsto_floor_mul_div r₁ p₁.scaleTop V (hA0.trans hAV).le
  have ha₁ : ∀ᶠ i in atTop,0<a₁ i := hφ'.eventually (ha.mono (fun _ H=>H.1))
  have hav' : ∀ᶠ i in atTop,a₁ i≤v i := by
    filter_upwards [hA₁.eventually_lt hv hAV,p₁.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i h hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hi).mp h).le
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r₁ i) atTop (𝓝 (F V)) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₁ a₁ v ha₁ hav' hA₁ hv
    rw [hFA,sub_zero] at H
    exact H
  have hAb : ∀ᶠ i in atTop,a₁ i≤b i := hsrc.mono (fun _ H=>H.increasing.le)
  have hMassB : Tendsto (fun i => ((P i).card:ℝ)/r₁ i) atTop (𝓝 (F B-F A)) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₁ a₁ b ha₁ hAb hA₁ hB
    apply H.congr'
    filter_upwards [hsrc] with i hi
    have hh : b i≤v i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi.max_mem).1).2
    have hEq : (Finset.Icc (a₁ i) (b i)).filter (·∈S₁ i)=P i := by
      ext x
      constructor
      · intro hx
        obtain ⟨hI,hMem⟩ := Finset.mem_filter.mp hx
        obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hr.trans hh⟩,hMem⟩
      · intro hx
        exact Finset.mem_filter.mpr ⟨hi.bounds hx,hi.included x hx⟩
    rw [hEq]
  have hflat : F B=F V := by
    have HE := tendsto_nhds_unique hMassB hmass
    rwa [hFA,sub_zero] at HE
  rw [hFA,sub_zero] at hspan
  exact ⟨⟨S₁,r₁,n₁,a₁,b,P,B,g,k,p₁,hφ'.eventually hn,(fun d hh=>hφ'.eventually (hd d hh)),
    hA₁,hB,hN₁,hmass,hsrc,hg,hk,hBV,hflat,hspan⟩⟩

namespace NormalizedEarlyProfile
variable {F : ℝ→ℝ} {A N V w : ℝ}

noncomputable def offset (q : NormalizedEarlyProfile F A N V w) : ℝ :=
  (q.k:ℝ)*(2*(q.B-A)-((q.k:ℝ)+1)*(q.g:ℝ)*w)

theorem fold (q : NormalizedEarlyProfile F A N V w) (j : ℕ) (hj : 2*q.k≤j)
    (hdiv : q.g∣j) (hN : 0<N) :
    N≤(j:ℝ)*A+q.offset ∨ (j:ℝ)*q.B-q.offset≤N := by
  have hC : ∀ᶠ i in atTop,(q.g:ℤ)∣(q.n i:ℤ)-(j:ℤ)*q.a i := by
    filter_upwards [q.divTarget q.g q.stepPos] with i hi
    exact dvd_sub (by exact_mod_cast hi) (dvd_mul_of_dvd_left (by exact_mod_cast hdiv) _)
  have H := lev_actual_shift_obstruction (P:=q.P) q.a q.b q.n (fun _=>0) j 0 q.g q.k hj
    q.realized.scaleTop q.minLimit q.maxLimit q.targetLimit
    (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds) q.massLimit q.source q.noTarget
    (Eventually.of_forall (fun i=>(q.S i).zero_mem)) (by simpa using hC) (by simpa using hN)
  simpa only [Nat.cast_zero,zero_mul,zero_add,offset] using H

theorem mixed_rankOne (q : NormalizedEarlyProfile F A N V w) (hg : q.g=1)
    (j t : ℕ) (hj : 2*q.k≤j) {x : ℝ} (hX : (t:ℝ)*x<N)
    (hL : (t:ℝ)*x+(j:ℝ)*A+q.offset<N) (hR : N<(t:ℝ)*x+(j:ℝ)*q.B-q.offset) :
    ¬SelectedLimit q.S q.r x := by
  apply lev_no_selectedLimit_step_one (P:=q.P) q.a q.b q.n j t q.k hj
    q.realized.scaleTop q.minLimit q.maxLimit q.targetLimit q.massLimit
  · simpa only [hg] using q.source
  · exact q.noTarget
  · exact hX
  · simpa only [offset,hg,Nat.cast_one,mul_one] using hL
  · simpa only [offset,hg,Nat.cast_one,mul_one] using hR

end NormalizedEarlyProfile
end JSP000299
