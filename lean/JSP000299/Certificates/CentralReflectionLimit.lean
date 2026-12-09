import JSP000299.Certificates.PhysicalReflection
import JSP000299.Certificates.CentralRealization
import JSP000299.SemigroupWindowLimit

open Filter Topology

namespace JSP000299.Certificates

/-- A genuine anchored target forbids simultaneous occupation of two
reflected physical windows. The closed real bounds are justified by
shrinking the source slice only; no disjointness of the original windows
is required. -/
theorem realized_anchored_reflection
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n w : ℕ→ℕ)
    {N W lo hi u v : ℝ}
    (hlo : 0≤lo) (hio : lo<hi) (hu : 0≤u) (huv : u≤v)
    (hl : lo+v+W≤N) (hr : N≤hi+u+W)
    (hn : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hw : Tendsto (fun i => (w i:ℝ)/scale i) atTop (𝓝 W))
    (hwS : ∀ᶠ i in atTop, w i∈S i) (hnS : ∀ᶠ i in atTop, n i∉S i) :
    (F hi-F lo)+(F v-F u) ≤ hi-lo := by
  classical
  have hunit := (realized_standard_prefix_bounds p).2.2
  rcases huv.lt_or_eq with huv|rfl
  · by_contra! hev
    let ε := min ((v-u)/4) (((F hi-F lo)+(F v-F u)-(hi-lo))/4)
    have he : 0<ε := lt_min (by linarith only [huv]) (by linarith only [hev])
    have he' : ε≤(v-u)/4 := min_le_left _ _
    have he'' : ε≤((F hi-F lo)+(F v-F u)-(hi-lo))/4 := min_le_right _ _
    have hu' : 0<u+ε := by linarith only [hu,he]
    have huv' : u+ε<v-ε := by linarith only [huv,he']
    have hvl : lo+(v-ε)+W<N := by linarith only [hl,he]
    have hur : N<hi+(u+ε)+W := by linarith only [hr,he]
    let L (i : ℕ) := ⌊lo*scale i⌋₊
    let H (i : ℕ) := ⌊hi*scale i⌋₊
    let U (i : ℕ) := ⌊(u+ε)*scale i⌋₊
    let V (i : ℕ) := ⌊(v-ε)*scale i⌋₊
    have hL := JSP000299.tendsto_floor_mul_div scale p.scaleTop lo hlo
    have hH := JSP000299.tendsto_floor_mul_div scale p.scaleTop hi (hlo.trans hio.le)
    have hU := JSP000299.tendsto_floor_mul_div scale p.scaleTop (u+ε) hu'.le
    have hV := JSP000299.tendsto_floor_mul_div scale p.scaleTop (v-ε) (hu'.le.trans huv'.le)
    have hscale := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
    have hLH : ∀ᶠ i in atTop, L i≤H i := by
      filter_upwards [hL.eventually_lt hH hio,hscale] with i h hi
      exact_mod_cast ((div_lt_div_iff_of_pos_right hi).1 h).le
    have hUV : ∀ᶠ i in atTop, U i≤V i := by
      filter_upwards [hU.eventually_lt hV huv',hscale] with i h hi
      exact_mod_cast ((div_lt_div_iff_of_pos_right hi).1 h).le
    have hUP : ∀ᶠ i in atTop, 0<U i := by
      filter_upwards [hU.eventually (lt_mem_nhds hu')] with i hi
      by_contra! hz
      have eq : U i=0 := by omega
      change 0<(U i:ℝ)/scale i at hi
      simpa only [eq,Nat.cast_zero,zero_div,lt_self_iff_false] using hi
    let P (i : ℕ) := JSP000299.closedPrefix (S i) (H i) \ JSP000299.closedPrefix (S i) (L i)
    let Q (i : ℕ) := (Finset.Icc (U i) (V i)).filter (·∈S i)
    have hP : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 (F hi-F lo)) := by
      apply ((p.moving H hi hH).sub (p.moving L lo hL)).congr'
      filter_upwards [hLH] with i h
      have hsub := JSP000299.closedPrefix_mono (S i) h
      dsimp only [P]
      rw [← sub_div,← Nat.cast_sub (Finset.card_le_card hsub),← Finset.card_sdiff_of_subset hsub]
    have hQ : Tendsto (fun i => ((Q i).card:ℝ)/scale i) atTop (𝓝 (F (v-ε)-F (u+ε))) :=
      JSP000299.tendsto_semigroup_closedWindow_of_prefixLimit p U V hUP hUV hU hV
    have hwidth : Tendsto (fun i => ((H i-L i:ℕ):ℝ)/scale i) atTop (𝓝 (hi-lo)) := by
      apply (hH.sub hL).congr'
      filter_upwards [hLH] with i h
      rw [Nat.cast_sub h,sub_div]
    have hcap : (F hi-F lo)+(F (v-ε)-F (u+ε))≤hi-lo := by
      apply le_of_tendsto_of_tendsto (hP.add hQ) hwidth
      filter_upwards [hscale,((hL.add hV).add hw).eventually_lt hn hvl,
        hn.eventually_lt ((hH.add hU).add hw) hur,hwS,hnS] with i hi hl' hr' hws hns
      have hlN : L i+V i+w i<n i := by
        have h : ((L i+V i+w i:ℕ):ℝ)/scale i < (n i:ℝ)/scale i := by
          simpa only [Nat.cast_add,add_div] using hl'
        exact_mod_cast (div_lt_div_iff_of_pos_right hi).1 h
      have hrN : n i<H i+U i+w i := by
        have h : (n i:ℝ)/scale i < ((H i+U i+w i:ℕ):ℝ)/scale i := by
          simpa only [Nat.cast_add,add_div] using hr'
        exact_mod_cast (div_lt_div_iff_of_pos_right hi).1 h
      have hmem : ∀ x∈P i, x∈S i ∧ L i<x ∧ x≤H i := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hx,hNx⟩
        simp only [JSP000299.closedPrefix,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and] at hx hNx
        exact ⟨hx.2, lt_of_not_ge (fun hxL => hNx ⟨hxL,hx.2⟩), hx.1⟩
      have hnat := reflection_capacity_nat (A:=P i) (B:=Q i) (T:=n i-w i) (lo:=L i) (hi:=H i)
        (fun x hx => Finset.mem_Ioc.mpr (hmem x hx).2)
        (by
          intro b hb
          obtain ⟨hUb,hbV⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
          omega)
        (by
          intro x hx b hb hsum
          have hxs := (hmem x hx).1
          have hbs := (Finset.mem_filter.mp hb).2
          have hwle : w i≤n i := by omega
          have e : x+b+w i=n i := by omega
          exact hns (e ▸ (S i).add_mem ((S i).add_mem hxs hbs) hws))
      have hnat' : (((P i).card:ℝ)+(Q i).card) ≤ ((H i-L i:ℕ):ℝ) := by exact_mod_cast hnat
      simpa only [← add_div] using div_le_div_of_nonneg_right hnat' hi.le
    have h1 := hunit (v-ε) v (by linarith only [he])
    have h2 := hunit u (u+ε) (by linarith only [he])
    linarith only [hcap,h1,h2,hev,he'']
  · simpa only [sub_self,add_zero] using hunit lo hi hio.le

end JSP000299.Certificates
