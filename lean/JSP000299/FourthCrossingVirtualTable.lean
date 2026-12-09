import JSP000299.FourthCrossingTable

namespace JSP000299.FourthCrossing

set_option maxRecDepth 8192

def mod3a : NaturalLayerDual 3 3 where
  coeff := ![![2,1,0],![1,1,2],![0,3,1]]
  weight := ![3/11,5/11,1/11]
  low := 23/20
  high := 11/9

theorem mod3a_valid : mod3a.Valid targetQ capQ := by decide +kernel

def mod3b : NaturalLayerDual 3 3 where
  coeff := ![![2,1,0],![1,0,4],![0,2,3]]
  weight := ![9/19,1/19,5/19]
  low := 11/9
  high := 19/15

theorem mod3b_valid : mod3b.Valid targetQ capQ := by decide +kernel

def mod4a : NaturalLayerDual 1 4 where
  coeff := ![![1,1,1,1]]
  weight := ![1]
  low := 23/25
  high := 1

theorem mod4a_valid : mod4a.Valid targetQ capQ := by decide +kernel

def mod4b : NaturalLayerDual 4 4 where
  coeff := ![![2,1,0,0],![1,0,2,2],![0,2,1,2],![0,1,3,1]]
  weight := ![10/25,5/25,6/25,3/25]
  low := 1
  high := 26/25

theorem mod4b_valid : mod4b.Valid targetQ capQ := by decide +kernel

def mod4c : NaturalLayerDual 4 4 where
  coeff := ![![2,0,1,1],![1,2,0,1],![1,1,2,0],![0,0,3,4]]
  weight := ![7/37,14/37,9/37,4/37]
  low := 16/15
  high := 37/34

theorem mod4c_valid : mod4c.Valid targetQ capQ := by decide +kernel

def mod4d : NaturalLayerDual 4 4 where
  coeff := ![![2,0,1,1],![1,2,0,1],![1,1,2,0],![0,1,0,7]]
  weight := ![2/12,3/12,5/12,1/12]
  low := 37/34
  high := 12/11

theorem mod4d_valid : mod4d.Valid targetQ capQ := by decide +kernel

def mod4e : NaturalLayerDual 4 4 where
  coeff := ![![2,0,1,1],![1,2,0,1],![1,1,2,0],![0,0,1,8]]
  weight := ![9/59,18/59,23/59,4/59]
  low := 12/11
  high := 59/54

theorem mod4e_valid : mod4e.Valid targetQ capQ := by decide +kernel

end JSP000299.FourthCrossing
