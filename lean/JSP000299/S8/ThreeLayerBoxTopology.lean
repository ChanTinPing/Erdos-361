import JSP000299.S8.ThreeLayerBoxCheck

namespace JSP000299.S8.ThreeLayerBoxes

def Rect.rejected (mid : Bool) (r : Rect) : Prop :=
  (59/14-2*r.a0<r.b0 ∨ r.b1-r.a0<r.mass) ∨
  if mid then (79/63≤r.a0 ∨ r.b1≤r.a0+8/21 ∨ 135/28-5*r.a0/2≤r.b0)
  else r.b1≤8/5
instance (mid : Bool) (r : Rect) : Decidable (r.rejected mid) := by
  cases mid <;> unfold Rect.rejected <;> infer_instance

theorem covers_of_rejected {mid : Bool} {r : Rect} (hr : r.rejected mid) : Covered mid r := by
  intro F A B hb hs hp
  rcases hb with ⟨al,au,bl,bu⟩
  exfalso
  rcases hr with (ht|hm)|hr
  · have h' : (59:ℝ)/14-2*(r.a0:ℝ)<(r.b0:ℝ) := by simpa using (Rat.cast_lt (K:=ℝ)).mpr ht
    have H := hp.inputs.earlyTop
    change B≤(59:ℝ)/14-2*A at H
    linarith only [h',bl,al,H]
  · have h' : (r.b1:ℝ)-(r.a0:ℝ)<47/84-(r.a1:ℝ)/3 := by
      unfold Rect.mass at hm
      simpa using (Rat.cast_lt (K:=ℝ)).mpr hm
    linarith only [h',bu,al,au,hp.inputs.earlyMass,hp.inputs.earlySpan]
  cases mid
  · change r.b1≤8/5 at hr
    change (8:ℝ)/5<B at hs
    have hr' : (r.b1:ℝ)≤8/5 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr
    linarith only [hs,bu,hr']
  · change 79/63≤r.a0 ∨ r.b1≤r.a0+8/21 ∨ 135/28-5*r.a0/2≤r.b0 at hr
    change A<79/63 ∧ A+8/21<B ∧ B<gapD A-A at hs
    rcases hr with hr|hr|hr
    · have hr' : (79:ℝ)/63≤(r.a0:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr
      linarith only [hs.1,al,hr']
    · have hr' : (r.b1:ℝ)≤(r.a0:ℝ)+8/21 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr
      linarith only [hs.2.1,al,bu,hr']
    · have hr' : (135:ℝ)/28-5*(r.a0:ℝ)/2≤(r.b0:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr
      obtain ⟨_,_,hy⟩ := hs
      unfold gapD at hy
      linarith only [hy,bl,al,hr']

def splitA (r l u : Rect) : Prop :=
  l.a0≤r.a0 ∧ r.a1≤u.a1 ∧ u.a0≤l.a1 ∧
  l.b0≤r.b0 ∧ u.b0≤r.b0 ∧ r.b1≤l.b1 ∧ r.b1≤u.b1
def splitB (r l u : Rect) : Prop :=
  l.b0≤r.b0 ∧ r.b1≤u.b1 ∧ u.b0≤l.b1 ∧
  l.a0≤r.a0 ∧ u.a0≤r.a0 ∧ r.a1≤l.a1 ∧ r.a1≤u.a1
instance (r l u : Rect) : Decidable (splitA r l u) := by unfold splitA; infer_instance
instance (r l u : Rect) : Decidable (splitB r l u) := by unfold splitB; infer_instance

theorem covers_of_splitA {mid : Bool} {r l u : Rect}
    (h : splitA r l u) (hl : Covered mid l) (hu : Covered mid u) : Covered mid r := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  intro F A B hr hs hp
  rcases hr with ⟨ha,ha',hb,hb'⟩
  by_cases hA : A≤(l.a1:ℝ)
  · exact hl ⟨(by exact_mod_cast a : (l.a0:ℝ)≤(r.a0:ℝ)).trans ha,hA,
      (by exact_mod_cast d : (l.b0:ℝ)≤(r.b0:ℝ)).trans hb,hb'.trans (by exact_mod_cast f)⟩ hs hp
  · exact hu ⟨(by exact_mod_cast c : (u.a0:ℝ)≤(l.a1:ℝ)).trans (le_of_not_ge hA),
      ha'.trans (by exact_mod_cast b),
      (by exact_mod_cast e : (u.b0:ℝ)≤(r.b0:ℝ)).trans hb,hb'.trans (by exact_mod_cast g)⟩ hs hp

theorem covers_of_splitB {mid : Bool} {r l u : Rect}
    (h : splitB r l u) (hl : Covered mid l) (hu : Covered mid u) : Covered mid r := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  intro F A B hr hs hp
  rcases hr with ⟨ha,ha',hb,hb'⟩
  by_cases hB : B≤(l.b1:ℝ)
  · exact hl ⟨(by exact_mod_cast d : (l.a0:ℝ)≤(r.a0:ℝ)).trans ha,ha'.trans (by exact_mod_cast f),
      (by exact_mod_cast a : (l.b0:ℝ)≤(r.b0:ℝ)).trans hb,hB⟩ hs hp
  · exact hu ⟨(by exact_mod_cast e : (u.a0:ℝ)≤(r.a0:ℝ)).trans ha,ha'.trans (by exact_mod_cast g),
      (by exact_mod_cast c : (u.b0:ℝ)≤(l.b1:ℝ)).trans (le_of_not_ge hB),hb'.trans (by exact_mod_cast b)⟩ hs hp

end JSP000299.S8.ThreeLayerBoxes
