import JSP000299.Certificates.CentralTypedRows

open JSP000299.S8.ThreeLayerBoxes (RawTerms rawValue)
namespace JSP000299.Certificates.CentralEnhanced
open CentralTyped

local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

structure Profile (r : Rect) (F : ℝ→ℝ) where
  base : CentralTyped.Profile r F
  reflect : ∀ (c d : ℕ) (lo hi s t : ℝ),
    0≤lo → lo<hi → 0≤s → s≤t →
    lo+t+((c:ℝ)*base.a+(d:ℝ)*base.m)≤N₀ →
    N₀≤hi+s+((c:ℝ)*base.a+(d:ℝ)*base.m) →
    (F hi-F lo)+(F t-F s)≤hi-lo
  grow : ∀ (k : ℕ) (s t : ℝ),
    base.a≤s → base.a≤t → s≤C₀-3*base.a → t≤C₀-3*base.a →
    F s+(k:ℝ)*F t≤F (s+(k:ℝ)*base.m)-F (((k:ℝ)+1)*base.a)

inductive Row where
  | basic (row : CentralTyped.Row)
  | monoSpan (i j : ℕ)
  | unitSpan (i j : ℕ)
  | plateauSpan (i j : ℕ)
  | cap (i c d : ℕ)
  | translation (i j c d : ℕ)
  | reflection (i j p q c d : ℕ)
  | growth (i j p q k : ℕ)
  | ceiling (i : ℕ)

namespace Row

def terms (r : Rect) : Row → RawTerms
  | .basic s => s.terms r
  | .monoSpan i j => [(j,1),(i,-1)]
  | .unitSpan i j | .plateauSpan i j => [(i,1),(j,-1)]
  | .cap i c d => [(i,1),(i+r.l c d,-1)]
  | .translation i j c d => [(j,1),(j+r.l c d,-1),(i,-1),(i+r.h c d,1)]
  | .reflection i j p q _ _ => [(i,1),(j,-1),(p,1),(q,-1)]
  | .growth i j p q k => [(i,1),(j,k),(p,-1),(q,1)]
  | .ceiling i => [(i,1)]

def rhs (r : Rect) : Row → ℚ
  | .basic s => s.rhs r
  | .cap _ c d => r.q (r.h c d)
  | .unitSpan i j | .reflection i j _ _ _ _ => r.t i-r.t j
  | .ceiling _ => 37/9
  | _ => 0

def Good (r : Rect) : Row → Prop
  | .basic s => s.Good r
  | .monoSpan i j | .unitSpan i j => i≤j
  | .plateauSpan i j => i≤j ∧ r.m1≤r.t j ∧ r.t i≤37/9-3*r.a1
  | .cap _ c d => 0<c+d
  | .translation i j c d => i≤j ∧ 0<c+d
  | .reflection i j p q c d =>
    0≤r.t j ∧ r.t j<r.t i ∧ 0≤r.t q ∧ r.t q≤r.t p ∧
    r.t j+r.t p+r.q (r.h c d)≤28/3 ∧ 28/3≤r.t i+r.t q+r.q (r.l c d)
  | .growth i j p q k =>
    r.a1≤r.t i ∧ r.a1≤r.t j ∧ r.t i≤37/9-3*r.a1 ∧ r.t j≤37/9-3*r.a1 ∧
    r.t i+k*r.m1≤r.t p ∧ r.t q≤(k+1)*r.a0
  | .ceiling _ => True

instance (r : Rect) (row : Row) : Decidable (row.Good r) := by
  cases row <;> unfold Good <;> infer_instance

theorem sound {r : Rect} {F : ℝ→ℝ} (h : Profile r F) (s : Row) (hs : s.Good r) :
    rawValue (fun i => F (r.t i:ℝ)) (s.terms r) ≤ (s.rhs r:ℝ) := by
  let p := h.base
  have lo (c d : ℕ) : (r.q (r.l c d):ℝ)≤(c:ℝ)*p.a+(d:ℝ)*p.m := by
    rw [r.lin_lo]; exact p.modulus_lo c d
  have hi (c d : ℕ) : (c:ℝ)*p.a+(d:ℝ)*p.m≤(r.q (r.h c d):ℝ) := by
    rw [r.lin_hi]; exact p.modulus_hi c d
  have hShift (i j : ℕ) : (r.t (i+j):ℝ)=(r.t i:ℝ)-(r.q j:ℝ) := by
    rw [r.t_shift,Rat.cast_sub]
  cases s with
  | basic s => exact s.sound p hs
  | monoSpan i j =>
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hs
    simp [terms,rhs,rawValue]
    linarith only [p.mono ht]
  | unitSpan i j =>
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hs
    simpa [terms,rhs,rawValue,sub_eq_add_neg] using p.unit _ _ ht
  | plateauSpan i j =>
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hs.1
    have ha : (r.t i:ℝ)≤C₀-3*(r.a1:ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hs.2.2
    have hP := p.beforeTop_box _ _ (by exact_mod_cast hs.2.1) ht ha
    simp [terms,rhs,rawValue,hP]
  | cap i c d =>
    have hx := uncertainModulus_capacity p.mono (p.trueModulus c d hs) (lo c d) (hi c d) (r.t i:ℝ)
    simpa only [aperyMass,terms,rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,
      neg_one_mul,add_zero,hShift,sub_eq_add_neg] using hx
  | translation i j c d =>
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hs.1
    have hx := uncertainModulus_translate p.mono (p.trueModulus c d hs.2) (lo c d) (hi c d) ht
    simp only [terms,rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,
      add_zero,hShift,Rat.cast_zero]
    linarith only [hx]
  | reflection i j u v c d =>
    rcases hs with ⟨hj,hij,hv,huv,hl,hr⟩
    have hl' : (r.t j:ℝ)+(r.t u:ℝ)+(r.q (r.h c d):ℝ)≤N₀ := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hl
    have hr' : N₀≤(r.t i:ℝ)+(r.t v:ℝ)+(r.q (r.l c d):ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hr
    have H := h.reflect c d (r.t j:ℝ) (r.t i:ℝ) (r.t v:ℝ) (r.t u:ℝ)
      (by exact_mod_cast hj) (by exact_mod_cast hij) (by exact_mod_cast hv) (by exact_mod_cast huv)
      (by change _+_+((c:ℝ)*p.a+(d:ℝ)*p.m)≤_; linarith only [hl',hi c d])
      (by change _≤_+_+((c:ℝ)*p.a+(d:ℝ)*p.m); linarith only [hr',lo c d])
    simp only [terms,rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,add_zero,Rat.cast_sub]
    linarith only [H]
  | growth i j u v k =>
    rcases hs with ⟨hi0,hj0,hi1,hj1,hu,hv⟩
    have hA (x : ℕ) (hx : r.a1≤r.t x) : p.a≤(r.t x:ℝ) :=
      p.a_bounds.2.trans (by exact_mod_cast hx)
    have hB (x : ℕ) (hx : r.t x≤37/9-3*r.a1) : (r.t x:ℝ)≤C₀-3*p.a := by
      have hx' : (r.t x:ℝ)≤C₀-3*(r.a1:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hx
      linarith only [p.a_bounds.2,hx']
    have hu' : (r.t i:ℝ)+(k:ℝ)*(r.m1:ℝ)≤(r.t u:ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hu
    have hv' : (r.t v:ℝ)≤((k:ℝ)+1)*(r.a0:ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hv
    have ha :=
      h.grow k (r.t i:ℝ) (r.t j:ℝ) (hA _ hi0) (hA _ hj0) (hB _ hi1) (hB _ hj1)
    have hU := p.mono (show (r.t i:ℝ)+(k:ℝ)*p.m≤(r.t u:ℝ) by
        apply le_trans _ hu'; gcongr
        exact p.m_bounds.2)
    have hV := p.mono (show (r.t v:ℝ)≤((k:ℝ)+1)*p.a by
        refine hv'.trans ?_; gcongr
        exact p.a_bounds.1)
    simp only [terms,rhs,rawValue,Rat.cast_one,Rat.cast_natCast,one_mul,Rat.cast_neg,
      neg_one_mul,add_zero,Rat.cast_zero]
    linarith only [ha,hU,hV]
  | ceiling i =>
    have ht : (r.t i:ℝ)≤C₀ := by
      have hi' : r.t i≤37/9 := by unfold Rect.t Rect.q; apply sub_le_self; positivity
      simpa using (Rat.cast_le (K:=ℝ)).mpr hi'
    simpa [terms,rhs,rawValue] using p.cap _ ht

end Row
end JSP000299.Certificates.CentralEnhanced
