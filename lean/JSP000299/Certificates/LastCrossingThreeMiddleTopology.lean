import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes

def Rect.rejected (r : Rect) : Prop :=
  r.a1<10/9 ∨ 92/75<r.a0 ∨ r.b1<8/5 ∨
  37/9-2*r.a0<r.b0 ∨ 14/3-5*r.a0/2<r.b0 ∨ r.b1-r.a0<r.mass

instance (r : Rect) : Decidable r.rejected := by unfold Rect.rejected; infer_instance

theorem covers_of_rejected {r : Rect} (hr : r.rejected) : Covered r := by
  intro F A B hb hp
  rcases hb with ⟨al,au,bl,bu⟩
  exfalso
  rcases hr with hr|hr|hr|hr|hr|hr
  · have h : (r.a1:ℝ)<10/9 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    linarith only [h,au,hp.aMin]
  · have h : (92:ℝ)/75<(r.a0:ℝ) := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    linarith only [h,al,hp.aMax]
  · have h : (r.b1:ℝ)<8/5 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    linarith only [h,bu,hp.bMin]
  · have h : (37:ℝ)/9-2*(r.a0:ℝ)<(r.b0:ℝ) := by
      simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    linarith only [h,bl,al,hp.earlyTop]
  · have h : (14:ℝ)/3-5*(r.a0:ℝ)/2<(r.b0:ℝ) := by
      simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    have H := hp.upperGap
    unfold lastCrossingGap at H
    linarith only [h,bl,al,H]
  · have h : (r.b1:ℝ)-(r.a0:ℝ)<4/3-(r.a1:ℝ) := by
      unfold Rect.mass at hr
      simpa using (Rat.cast_lt (K:=ℝ)).mpr hr
    linarith only [h,bu,al,au,hp.earlyMass,hp.earlySpan]

def Rect.smallLev (r : Rect) : Prop := 7/6≤r.a0 ∧ r.a1≤199/168 ∧ r.b1≤137/84
instance (r : Rect) : Decidable r.smallLev := by unfold Rect.smallLev; infer_instance

theorem covers_of_smallLev {r : Rect} (h : r.smallLev) : Covered r := by
  intro F A B hb hp
  have h0 : (7:ℝ)/6≤(r.a0:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.1
  have h1 : (r.a1:ℝ)≤199/168 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.1
  have h2 : (r.b1:ℝ)≤137/84 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2
  exact hp.smallLev (h0.trans hb.1) (hb.2.1.trans h1) (hb.2.2.2.trans h2)

def splitA (r l u : Rect) : Prop :=
  l.a0≤r.a0 ∧ r.a1≤u.a1 ∧ u.a0≤l.a1 ∧
  l.b0≤r.b0 ∧ u.b0≤r.b0 ∧ r.b1≤l.b1 ∧ r.b1≤u.b1
def splitB (r l u : Rect) : Prop :=
  l.b0≤r.b0 ∧ r.b1≤u.b1 ∧ u.b0≤l.b1 ∧
  l.a0≤r.a0 ∧ u.a0≤r.a0 ∧ r.a1≤l.a1 ∧ r.a1≤u.a1
instance (r l u : Rect) : Decidable (splitA r l u) := by unfold splitA; infer_instance
instance (r l u : Rect) : Decidable (splitB r l u) := by unfold splitB; infer_instance

theorem covers_of_splitA {r l u : Rect}
    (h : splitA r l u) (hl : Covered l) (hu : Covered u) : Covered r := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  intro F A B hr hp
  rcases hr with ⟨ha,ha',hb,hb'⟩
  by_cases hA : A≤(l.a1:ℝ)
  · exact hl ⟨(by exact_mod_cast a : (l.a0:ℝ)≤(r.a0:ℝ)).trans ha,hA,
      (by exact_mod_cast d : (l.b0:ℝ)≤(r.b0:ℝ)).trans hb,hb'.trans (by exact_mod_cast f)⟩ hp
  · exact hu ⟨(by exact_mod_cast c : (u.a0:ℝ)≤(l.a1:ℝ)).trans (le_of_not_ge hA),
      ha'.trans (by exact_mod_cast b),
      (by exact_mod_cast e : (u.b0:ℝ)≤(r.b0:ℝ)).trans hb,hb'.trans (by exact_mod_cast g)⟩ hp

theorem covers_of_splitB {r l u : Rect}
    (h : splitB r l u) (hl : Covered l) (hu : Covered u) : Covered r := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  intro F A B hr hp
  rcases hr with ⟨ha,ha',hb,hb'⟩
  by_cases hB : B≤(l.b1:ℝ)
  · exact hl ⟨(by exact_mod_cast d : (l.a0:ℝ)≤(r.a0:ℝ)).trans ha,ha'.trans (by exact_mod_cast f),
      (by exact_mod_cast a : (l.b0:ℝ)≤(r.b0:ℝ)).trans hb,hB⟩ hp
  · exact hu ⟨(by exact_mod_cast e : (u.a0:ℝ)≤(r.a0:ℝ)).trans ha,ha'.trans (by exact_mod_cast g),
      (by exact_mod_cast c : (u.b0:ℝ)≤(l.b1:ℝ)).trans (le_of_not_ge hB),hb'.trans (by exact_mod_cast b)⟩ hp

end JSP000299.Certificates.LastCrossingThreeBoxes
