import JSP000299.LayerRowDual

namespace JSP000299.FourthCrossing

def targetQ : ℚ := 12
def capQ : ℚ := 23/5

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def ordinary6band0 : NaturalLayerDual 6 6 where
  coeff := ![![2,0,1,0,0,0],![1,1,0,1,0,1],![1,1,0,0,2,0],![1,0,1,1,1,0],![0,1,1,2,0,0],![0,1,1,1,0,2]]
  weight := ![3/19,1/19,7/19,5/19,2/19,9/19]
  low := 23/35
  high := 19/27

theorem ordinary6band0_valid : ordinary6band0.Valid targetQ capQ := by decide +kernel

def ordinary6band1 : NaturalLayerDual 6 6 where
  coeff := ![![2,0,1,0,0,0],![1,2,0,0,0,0],![1,1,0,0,1,2],![1,0,0,2,1,1],![1,0,0,1,3,0],![0,1,1,1,1,1]]
  weight := ![11/35,4/35,3/35,1/7,1/35,24/35]
  low := 19/27
  high := 35/48

theorem ordinary6band1_valid : ordinary6band1.Valid targetQ capQ := by decide +kernel

def ordinary6band2 : NaturalLayerDual 6 6 where
  coeff := ![![1,1,1,0,0,1],![1,1,0,1,1,0],![1,0,1,2,0,0],![0,1,2,1,0,0],![0,0,2,1,0,4],![0,0,1,0,5,1]]
  weight := ![35/104,59/104,5/52,5/52,15/104,9/104]
  low := 35/48
  high := 52/69

theorem ordinary6band2_valid : ordinary6band2.Valid targetQ capQ := by decide +kernel

def ordinary6band3 : NaturalLayerDual 6 6 where
  coeff := ![![1,1,1,0,0,1],![1,1,0,1,1,0],![1,1,0,1,0,2],![1,0,1,1,1,1],![0,1,1,2,0,1],![0,1,1,1,2,0]]
  weight := ![3/8,3/16,1/8,5/16,1/16,1/4]
  low := 52/69
  high := 16/21

theorem ordinary6band3_valid : ordinary6band3.Valid targetQ capQ := by decide +kernel

def ordinary7band0 : NaturalLayerDual 4 7 where
  coeff := ![![1,0,1,0,1,1,0],![0,2,0,1,0,0,1],![1,0,1,0,0,1,2],![0,0,0,3,1,0,1]]
  weight := ![5/6,1/2,1/6,1/6]
  low := 23/40
  high := 3/5

theorem ordinary7band0_valid : ordinary7band0.Valid targetQ capQ := by decide +kernel

def ordinary7band1 : NaturalLayerDual 7 7 where
  coeff := ![![2,0,1,0,0,0,0],![1,2,0,0,0,0,0],![0,0,3,0,1,0,0],![0,0,2,0,1,1,2],![0,0,1,1,1,2,1],![0,0,0,3,1,0,2],![0,0,0,1,4,0,1]]
  weight := ![1/4,1/2,7/160,19/240,221/480,19/120,31/480]
  low := 3/5
  high := 160/249

theorem ordinary7band1_valid : ordinary7band1.Valid targetQ capQ := by decide +kernel

def ordinary7band2 : NaturalLayerDual 7 7 where
  coeff := ![![1,1,1,0,0,0,1],![1,1,0,1,0,1,0],![1,1,0,0,2,0,0],![1,0,1,1,1,0,0],![0,2,0,1,1,0,0],![0,0,3,1,0,0,0],![0,0,1,1,1,2,2]]
  weight := ![19/61,19/61,11/61,12/61,6/61,3/61,21/61]
  low := 160/249
  high := 23/35

theorem ordinary7band2_valid : ordinary7band2.Valid targetQ capQ := by decide +kernel

def ordinary8band0 : NaturalLayerDual 6 8 where
  coeff := ![![1,0,1,0,1,0,1,0],![1,0,0,1,1,1,0,0],![0,1,1,1,0,0,1,0],![0,1,1,0,1,1,0,0],![1,1,0,0,0,0,1,2],![0,0,0,2,0,2,0,2]]
  weight := ![1/3,1/3,1/3,1/3,1/3,1/6]
  low := 23/45
  high := 6/11

theorem ordinary8band0_valid : ordinary8band0.Valid targetQ capQ := by decide +kernel

def ordinary8band1 : NaturalLayerDual 7 8 where
  coeff := ![![1,1,0,1,0,0,0,1],![1,1,0,0,1,0,1,0],![1,0,1,0,1,1,0,0],![0,2,1,0,0,0,0,1],![0,0,2,1,1,0,0,0],![0,0,1,1,0,2,1,1],![0,0,1,0,3,0,0,2]]
  weight := ![17/46,25/46,2/23,1/23,4/23,21/46,3/46]
  low := 6/11
  high := 23/40

theorem ordinary8band1_valid : ordinary8band1.Valid targetQ capQ := by decide +kernel

def ordinary9band0 : NaturalLayerDual 2 9 where
  coeff := ![![1,1,0,0,1,0,0,0,1],![0,0,1,1,0,1,1,1,0]]
  weight := ![1,1]
  low := 23/50
  high := 1/2

theorem ordinary9band0_valid : ordinary9band0.Valid targetQ capQ := by decide +kernel

def ordinary10band0 : NaturalLayerDual 10 10 where
  coeff := ![![1,1,0,0,0,1,0,0,0,1],![1,1,0,0,0,0,1,0,1,0],![1,0,1,0,0,0,1,1,0,0],![0,1,1,0,0,1,0,1,0,0],![0,1,0,1,1,0,0,1,0,0],![1,0,0,1,0,0,0,1,2,0],![0,1,0,1,0,0,1,1,0,1],![0,0,1,1,1,0,0,0,1,1],![0,0,0,1,1,1,1,0,1,0],![1,0,0,0,1,0,0,1,1,2]]
  weight := ![21/58,4/29,34/87,22/87,14/87,1/87,5/58,31/87,67/174,17/174]
  low := 23/55
  high := 29/65

theorem ordinary10band0_valid : ordinary10band0.Valid targetQ capQ := by decide +kernel

def ordinary10band1 : NaturalLayerDual 8 10 where
  coeff := ![![0,1,1,1,0,0,0,0,1,0],![1,0,1,0,0,0,1,1,0,1],![1,0,0,0,1,1,1,0,0,1],![1,0,0,0,1,1,0,1,1,0],![0,1,1,0,1,0,0,0,1,1],![0,1,0,1,0,0,1,2,0,0],![0,0,1,1,0,1,0,2,0,0],![1,0,0,1,0,1,0,0,1,2]]
  weight := ![8/13,3/26,17/26,5/26,2/13,3/13,3/26,1/26]
  low := 29/65
  high := 23/50

theorem ordinary10band1_valid : ordinary10band1.Valid targetQ capQ := by decide +kernel

def ordinary11band0 : NaturalLayerDual 11 11 where
  coeff := ![![1,1,0,1,0,0,0,0,0,0,0],![1,0,1,0,0,1,0,0,0,1,0],![0,1,1,0,1,0,0,0,0,1,0],![0,1,1,0,0,1,0,0,1,0,0],![1,0,0,1,0,0,0,1,1,0,1],![0,1,0,0,1,1,0,0,1,0,1],![0,1,0,0,1,0,1,1,0,0,1],![0,0,1,0,1,1,0,1,0,0,1],![0,0,0,1,1,1,0,1,0,1,0],![0,0,0,1,0,1,2,0,1,0,0],![0,0,1,1,0,0,1,0,0,1,2]]
  weight := ![3/80,17/40,15/32,3/40,43/80,11/160,7/20,3/160,3/32,51/160,1/80]
  low := 23/60
  high := 2/5

theorem ordinary11band0_valid : ordinary11band0.Valid targetQ capQ := by decide +kernel

def ordinary12band0 : NaturalLayerDual 12 12 where
  coeff := ![![1,1,0,0,0,0,1,0,0,0,0,1],![1,0,1,0,0,1,0,0,0,0,0,1],![1,0,1,0,0,0,1,0,0,0,1,0],![0,1,1,0,1,0,0,0,0,0,0,1],![0,1,0,1,0,1,0,0,0,1,0,0],![0,0,1,1,0,1,0,0,1,0,0,0],![1,0,0,1,0,0,0,1,0,0,1,1],![0,1,0,0,1,1,0,0,0,0,1,1],![0,1,0,0,0,0,1,1,1,1,0,0],![0,0,1,0,0,1,1,1,0,0,0,1],![0,0,0,1,1,0,0,1,1,1,0,0],![1,0,0,0,0,0,1,0,1,1,1,1]]
  weight := ![11/68,15/68,1/2,3/68,11/68,11/68,7/68,13/34,1/4,5/68,39/68,1/68]
  low := 23/65
  high := 3/8

theorem ordinary12band0_valid : ordinary12band0.Valid targetQ capQ := by decide +kernel

def ordinary13band0 : NaturalLayerDual 13 13 where
  coeff := ![![1,1,0,0,0,0,0,0,1,0,1,0,0],![1,0,1,0,0,0,0,0,1,1,0,0,0],![1,0,0,1,1,0,0,0,0,0,0,0,1],![1,0,0,0,1,1,0,0,0,0,1,0,0],![1,0,0,0,0,1,1,0,1,0,0,0,0],![0,1,1,0,0,0,1,0,0,0,1,0,0],![0,1,0,1,0,0,0,1,0,0,0,2,0],![0,0,0,1,1,0,0,0,1,2,0,0,0],![0,0,0,1,0,0,1,2,0,0,1,0,0],![0,0,0,0,1,1,0,2,0,0,1,0,0],![0,0,0,1,0,1,1,0,0,1,0,0,2],![0,0,0,1,0,1,0,0,1,1,1,0,1],![0,0,0,0,1,1,1,0,1,0,0,0,2]]
  weight := ![1/74,19/37,11/74,35/148,13/148,18/37,1/2,21/148,1/148,9/37,7/37,1/74,17/74]
  low := 23/70
  high := 1/3

theorem ordinary13band0_valid : ordinary13band0.Valid targetQ capQ := by decide +kernel

def ordinary14band0 : NaturalLayerDual 14 14 where
  coeff := ![![1,0,1,0,0,1,0,0,0,0,0,0,0,1],![1,0,1,0,0,0,0,0,1,0,1,0,0,0],![0,1,1,0,1,0,0,0,0,0,0,0,0,1],![0,1,0,1,0,0,0,1,0,1,0,0,0,0],![1,0,0,1,0,0,0,0,1,0,0,1,0,1],![1,0,0,0,0,1,0,0,1,0,1,0,1,0],![0,1,0,1,0,0,1,0,0,0,0,0,1,1],![0,0,1,0,0,0,1,1,1,0,0,0,1,0],![0,0,0,1,0,1,0,1,0,1,0,1,0,0],![0,0,0,0,1,1,1,0,0,1,0,1,0,0],![0,1,0,0,0,0,0,0,1,1,1,2,0,0],![0,0,0,0,1,0,1,1,0,0,1,1,1,0],![0,0,0,0,1,0,0,1,2,0,1,0,0,1],![0,0,0,0,0,1,0,0,1,2,1,0,2,0]]
  weight := ![67/320,29/80,21/64,13/32,57/320,1/4,41/160,1/10,51/320,27/80,3/320,49/160,9/320,7/160]
  low := 23/75
  high := 6/19

theorem ordinary14band0_valid : ordinary14band0.Valid targetQ capQ := by decide +kernel

def ordinary16band0 : NaturalLayerDual 16 16 where
  coeff := ![![1,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0],![1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0],![1,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0],![0,1,1,0,0,0,1,0,0,0,0,0,0,0,1,0],![0,0,1,1,0,1,0,0,0,0,0,0,0,1,0,0],![0,0,1,0,1,0,1,0,0,0,0,1,0,0,0,0],![0,1,0,0,1,0,0,0,1,0,0,0,0,1,1,0],![0,1,0,0,0,1,0,0,0,1,1,0,0,0,0,1],![0,0,1,0,0,0,0,1,0,0,2,1,0,0,0,0],![0,0,0,0,0,1,1,1,0,0,1,0,1,0,0,0],![1,0,1,0,0,0,0,0,0,0,0,0,1,0,2,1],![0,0,0,1,1,0,0,0,0,0,1,1,0,0,1,1],![0,0,0,0,0,1,0,1,0,1,0,2,0,0,1,0],![0,0,0,0,0,0,1,0,1,2,0,1,0,0,1,0],![0,0,0,0,0,0,0,1,0,2,2,0,1,0,0,0],![0,0,0,0,0,0,0,1,1,2,0,1,0,0,0,2]]
  weight := ![29/189,341/945,311/945,74/945,221/945,14/27,383/945,49/135,4/315,107/315,148/945,8/105,4/63,4/63,4/189,191/945]
  low := 23/85
  high := 3/11

theorem ordinary16band0_valid : ordinary16band0.Valid targetQ capQ := by decide +kernel

end JSP000299.FourthCrossing
