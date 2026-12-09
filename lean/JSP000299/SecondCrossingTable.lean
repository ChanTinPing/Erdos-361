import JSP000299.LayerRowDual

namespace JSP000299.SecondCrossing

def targetQ : ℚ := 56/3
def capQ : ℚ := 307/55

/-- All rational table rows at 921/3080, read back in their exact
fractions from the fixed native proof. -/
def l8 : NaturalLayerDual 6 8 :=
  ⟨![![1, 1, 1, 0, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 1, 1, 0], ![1, 1, 1, 0, 0, 0, 1, 2], ![0, 0, 0, 3, 1, 2, 0, 0], ![0, 0, 0, 2, 0, 1, 5, 0], ![0, 0, 0, 0, 0, 7, 1, 0]],
   ![142/186, 22/186, 22/186, 44/186, 27/186, 7/186], 5/8, 104/165⟩

theorem l8_valid : l8.Valid targetQ capQ := by decide +kernel

def l7 : NaturalLayerDual 3 7 :=
  ⟨![![1, 1, 1, 1, 0, 0, 1], ![1, 0, 1, 1, 1, 1, 1], ![0, 1, 0, 0, 3, 3, 0]],
   ![3/4, 1/4, 1/4], 5/7, 364/495⟩

theorem l7_valid : l7.Valid targetQ capQ := by decide +kernel

def l6 : NaturalLayerDual 4 6 :=
  ⟨![![3, 0, 0, 0, 1, 0], ![2, 0, 1, 0, 0, 3], ![0, 2, 0, 2, 1, 1], ![0, 0, 4, 0, 1, 1]],
   ![6/22, 2/22, 11/22, 5/22], 5/6, 728/825⟩

theorem l6_valid : l6.Valid targetQ capQ := by decide +kernel

def l5lo : NaturalLayerDual 5 5 :=
  ⟨![![3, 0, 0, 1, 0], ![1, 3, 0, 0, 0], ![0, 1, 2, 3, 0], ![0, 0, 5, 0, 1], ![1, 0, 0, 3, 4]],
   ![49/304, 94/304, 22/304, 52/304, 63/304], 1, 38/35⟩

theorem l5lo_valid : l5lo.Valid targetQ capQ := by decide +kernel

def l5hi : NaturalLayerDual 5 5 :=
  ⟨![![1, 3, 0, 0, 0], ![2, 0, 2, 0, 1], ![1, 1, 1, 2, 1], ![2, 0, 0, 1, 5], ![0, 1, 3, 0, 4]],
   ![38/255, 41/255, 125/255, 5/255, 16/255], 38/35, 182/165⟩

theorem l5hi_valid : l5hi.Valid targetQ capQ := by decide +kernel

def l4lo : NaturalLayerDual 3 4 :=
  ⟨![![2, 2, 0, 0], ![2, 0, 1, 3], ![0, 2, 3, 1]],
   ![1/4, 1/4, 1/4], 5/4, 4/3⟩

theorem l4lo_valid : l4lo.Valid targetQ capQ := by decide +kernel

def l4md : NaturalLayerDual 3 4 :=
  ⟨![![2, 1, 1, 1], ![1, 2, 2, 0], ![0, 1, 1, 8]],
   ![9/25, 7/25, 2/25], 4/3, 25/18⟩

theorem l4md_valid : l4md.Valid targetQ capQ := by decide +kernel

def l4hi : NaturalLayerDual 4 4 :=
  ⟨![![2, 2, 0, 0], ![3, 0, 0, 2], ![0, 1, 5, 1], ![0, 1, 2, 7]],
   ![39/105, 9/105, 17/105, 10/105], 25/18, 307/220⟩

theorem l4hi_valid : l4hi.Valid targetQ capQ := by decide +kernel

def l3lo : NaturalLayerDual 3 3 :=
  ⟨![![2, 2, 0], ![2, 0, 3], ![0, 4, 1]],
   ![3/14, 4/14, 2/14], 307/220, 14/9⟩

theorem l3lo_valid : l3lo.Valid targetQ capQ := by decide +kernel

def l3hi : NaturalLayerDual 2 3 :=
  ⟨![![2, 1, 2], ![1, 3, 1]],
   ![2/5, 1/5], 14/9, 5/3⟩

theorem l3hi_valid : l3hi.Valid targetQ capQ := by decide +kernel

end JSP000299.SecondCrossing
