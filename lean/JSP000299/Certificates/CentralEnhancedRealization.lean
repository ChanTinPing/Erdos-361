import JSP000299.Certificates.CentralEnhancedList
import JSP000299.Certificates.CentralEnhancedGrowth
import JSP000299.Certificates.CentralReflectionLimit

open Filter Topology

namespace JSP000299.Certificates.CentralEnhanced
open CentralTyped

local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

def RectAdmissible (r : Rect) : Prop :=
  (37:ℚ)/45≤r.a0 ∧ r.a1≤1 ∧ r.a1<r.m0

instance (r : Rect) : Decidable (RectAdmissible r) := by unfold RectAdmissible; infer_instance

theorem no_excess_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ} {r : Rect}
    (checked : Covered r) (hr : RectAdmissible r)
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ→ℕ) {A M : ℝ}
    (haBox : (r.a0:ℝ)≤A ∧ A≤(r.a1:ℝ))
    (hmBox : (r.m0:ℝ)≤M ∧ M≤(r.m1:ℝ))
    (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop,n k∉S k)
    (hdeep : ∀ d : ℕ,0<d→∀ᶠ k in atTop,d∣n k)
    (hamem : ∀ᶠ k in atTop,a k∈S k)
    (hmmem : ∀ᶠ k in atTop,m k∈S k)
    (hmin : ∀ᶠ k in atTop,∀ x,x∈S k→0<x→a k≤x)
    (hmax : ∀ᶠ k in atTop,m k≤centralEarlyCap scale a k ∧
      ∀ x,x∈S k→x≤centralEarlyCap scale a k→x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M)) : False := by
  have hr0 : (37:ℝ)/45≤(r.a0:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.1
  have hr1 : (r.a1:ℝ)≤1 := by exact_mod_cast hr.2.1
  have hr2 : (r.a1:ℝ)<(r.m0:ℝ) := by exact_mod_cast hr.2.2
  have hA0 : C₀/5≤A := by linarith only [hr0,haBox.1]
  have hA1 : A≤1 := haBox.2.trans hr1
  have hAM : A<M := haBox.2.trans_lt (hr2.trans_le hmBox.1)
  have hA : 0<A := by linarith only [hA0]
  have hM : 0<M := hA.trans hAM
  have h4 : 4*A<C₀ := by linarith only [hA1]
  have g := centralEarlyGeometry_of_original p n a m hA0 hA1 hM.le hex
    hn hdeep hamem hmin hmax hN ha hm
  obtain ⟨hmono,hpos,hunit⟩ := realized_standard_prefix_bounds p
  have hcap (t : ℝ) (ht : t≤C₀) : F t≤C₀ := by
    have hx := hunit 0 C₀ (by norm_num)
    rw [p.vanish 0 le_rfl,sub_zero,sub_zero] at hx
    exact (hmono ht).trans hx
  have hw : (r.w:ℝ)≤F (C₀-3*A) := by
    simp only [Rect.w,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one]
    exact max_le (hpos _) ((sub_le_sub_left haBox.2 1).trans g.early)
  let base : CentralTyped.Profile r F :=
    ⟨A,M,haBox,hmBox,hmono,hpos,hcap,hunit,realized_prefix_vanish_to_least p a hmin ha,
     g.beforeTop,g.gapThree,g.gapTwo,hw,
     JSP000299.certificate_trueAperyModulus_combination p n a m hA hM hn hdeep hamem hmmem hN ha hm⟩
  refine (not_lt_of_ge (checked ⟨base,?_,?_⟩)) hex
  · intro c d lo hi u v hlo hio hu huv hl hv
    let x (i : ℕ) := c*a i+d*m i
    have hxS : ∀ᶠ i in atTop, x i∈S i := by
      filter_upwards [hamem,hmmem] with i ha' hm'
      exact (S i).add_mem ((S i).nsmul_mem ha' c) ((S i).nsmul_mem hm' d)
    have hx : Tendsto (fun i => (x i:ℝ)/scale i) atTop (𝓝 ((c:ℝ)*A+(d:ℝ)*M)) := by
      simpa only [x,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc] using
        (ha.const_mul (c:ℝ)).add (hm.const_mul (d:ℝ))
    exact realized_anchored_reflection p n x hlo hio hu huv hl hv hN hx hxS hn
  · intro k t u ht0 hu0 ht1 hu1
    exact central_multi_slice_growth_closed p a m k hA hAM h4
      ht0 hu0 ht1 hu1 ha hm hamem hmin hmax

end JSP000299.Certificates.CentralEnhanced
