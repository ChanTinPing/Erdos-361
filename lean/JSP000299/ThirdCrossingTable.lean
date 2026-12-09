import JSP000299.LayerRowDual

namespace JSP000299.ThirdCrossing

def targetQ : ℚ := 55/3
def capQ : ℚ := 67/12

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def ordinary4band0 : NaturalLayerDual 4 4 where
  coeff := ![![3,0,0,1],![1,3,0,0],![0,2,3,0],![0,1,1,5]]
  weight := ![41/136,13/136,39/136,19/136]
  low := 67/60
  high := 55/48

theorem ordinary4band0_valid : ordinary4band0.Valid targetQ capQ := by decide +kernel

def ordinary4band1 : NaturalLayerDual 4 4 where
  coeff := ![![2,1,0,2],![1,2,1,1],![1,1,3,0],![0,0,1,9]]
  weight := ![19/75,19/75,6/25,2/75]
  low := 5/4
  high := 75/58

theorem ordinary4band1_valid : ordinary4band1.Valid targetQ capQ := by decide +kernel

def ordinary4band2 : NaturalLayerDual 4 4 where
  coeff := ![![1,3,0,0],![2,1,0,2],![0,4,0,1],![0,1,5,0]]
  weight := ![3/65,31/65,3/65,1/5]
  low := 75/58
  high := 83/64

theorem ordinary4band2_valid : ordinary4band2.Valid targetQ capQ := by decide +kernel

def ordinary4band3 : NaturalLayerDual 3 4 where
  coeff := ![![2,2,0,0],![0,0,6,1],![0,0,4,5]]
  weight := ![1/2,1/26,5/26]
  low := 4/3
  high := 26/19

theorem ordinary4band3_valid : ordinary4band3.Valid targetQ capQ := by decide +kernel

def ordinary5band0 : NaturalLayerDual 5 5 where
  coeff := ![![0,0,2,4,1],![0,0,1,3,5],![0,0,2,1,6],![1,3,0,0,0],![2,1,1,0,0]]
  weight := ![34/185,11/185,16/185,1/5,2/5]
  low := 1
  high := 185/172

theorem ordinary5band0_valid : ordinary5band0.Valid targetQ capQ := by decide +kernel

def ordinary5band1 : NaturalLayerDual 5 5 where
  coeff := ![![1,0,4,0,0],![1,2,0,2,0],![1,2,1,0,1],![2,0,1,2,0],![0,1,1,1,7]]
  weight := ![1/9,2/9,2/9,2/9,1/9]
  low := 185/172
  high := 67/60

theorem ordinary5band1_valid : ordinary5band1.Valid targetQ capQ := by decide +kernel

def ordinary6band0 : NaturalLayerDual 6 6 where
  coeff := ![![1,2,1,0,0,0],![2,1,0,1,0,0],![3,0,0,0,1,0],![0,0,1,2,4,0],![0,0,2,2,1,2],![0,2,1,0,0,4]]
  weight := ![1/4,15/68,7/68,23/136,15/68,19/136]
  low := 5/6
  high := 68/75

theorem ordinary6band0_valid : ordinary6band0.Valid targetQ capQ := by decide +kernel

def ordinary6band1 : NaturalLayerDual 6 6 where
  coeff := ![![1,1,1,1,1,0],![0,0,4,0,1,2],![0,1,0,4,1,1],![0,1,1,1,4,0],![1,2,0,0,0,4],![2,0,0,1,1,3]]
  weight := ![27/40,3/40,1/20,1/40,1/8,1/10]
  low := 68/75
  high := 11/12

theorem ordinary6band1_valid : ordinary6band1.Valid targetQ capQ := by decide +kernel

def ordinary7band0 : NaturalLayerDual 7 7 where
  coeff := ![![0,3,1,0,0,0,0],![2,0,1,1,0,0,0],![0,0,0,1,2,5,0],![0,0,0,3,1,1,3],![0,0,1,0,4,0,3],![0,0,2,1,0,1,4],![1,0,0,0,3,0,4]]
  weight := ![1/3,37/78,177/1040,161/1560,157/1560,11/240,2/39]
  low := 5/7
  high := 55/72

theorem ordinary7band0_valid : ordinary7band0.Valid targetQ capQ := by decide +kernel

def ordinary8band0 : NaturalLayerDual 7 8 where
  coeff := ![![0,3,0,1,0,0,0,0],![1,0,3,0,0,0,0,0],![1,1,1,1,0,0,0,0],![1,0,0,1,3,0,0,0],![0,0,0,0,0,2,7,1],![0,0,0,0,0,5,1,4],![0,0,0,0,2,1,3,4]]
  weight := ![8/57,8/57,11/19,16/57,5/57,17/114,3/38]
  low := 5/8
  high := 55/84

theorem ordinary8band0_valid : ordinary8band0.Valid targetQ capQ := by decide +kernel

def ordinary9band0 : NaturalLayerDual 9 9 where
  coeff := ![![1,0,2,1,0,0,0,0,0],![2,0,1,0,0,1,0,0,0],![1,0,1,0,1,1,1,0,0],![1,0,1,1,0,1,0,1,0],![0,0,2,0,0,2,1,1,0],![0,1,0,1,1,1,1,0,1],![0,1,1,0,0,0,4,0,0],![1,1,0,0,1,0,0,2,1],![1,0,0,1,0,1,1,1,2]]
  weight := ![23/88,5/88,3/44,13/88,3/44,49/88,3/44,3/8,3/88]
  low := 67/120
  high := 55/96

theorem ordinary9band0_valid : ordinary9band0.Valid targetQ capQ := by decide +kernel

def ordinary10band0 : NaturalLayerDual 10 10 where
  coeff := ![![0,1,1,1,1,0,0,0,1,0],![1,0,0,1,1,1,1,0,0,0],![1,1,0,0,1,0,1,1,0,0],![1,1,0,1,0,0,1,0,1,0],![1,1,0,1,0,1,0,0,0,1],![1,0,1,0,0,1,1,1,0,1],![0,0,0,0,0,4,2,0,1,0],![0,1,1,0,1,0,0,1,1,2],![0,0,0,0,0,0,4,3,1,1],![0,0,1,0,0,0,0,5,2,1]]
  weight := ![409/1073,332/1073,78/1073,182/1073,150/1073,331/1073,65/1073,254/1073,5/1073,79/1073]
  low := 67/132
  high := 55/108

theorem ordinary10band0_valid : ordinary10band0.Valid targetQ capQ := by decide +kernel


def threeLow : NaturalLayerDual 3 3 where
  coeff := ![![2,2,0],![2,0,3],![0,4,1]]
  weight := ![3/14,4/14,2/14]
  low := 67/48
  high := 14/9

theorem threeLow_valid : threeLow.Valid targetQ capQ := by decide +kernel

def threeHigh : NaturalLayerDual 2 3 where
  coeff := ![![2,2,0],![1,1,4]]
  weight := ![3/8,2/8]
  low := 14/9
  high := 8/5

theorem threeHigh_valid : threeHigh.Valid targetQ capQ := by decide +kernel

end JSP000299.ThirdCrossing
