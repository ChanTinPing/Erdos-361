import JSP000299.Certificates.CentralTypedCertificate

namespace JSP000299.Certificates.CentralTyped
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def typed072_069_088Rows : List (Row×ℚ) := [
  (.unit 0,(16 / 69)),
  (.unit 1,(16 / 69)),
  (.unit 2,(16 / 69)),
  (.unit 69,(38 / 69)),
  (.unit 70,(9 / 23)),
  (.unit 71,(16 / 69)),
  (.unit 138,(4 / 69)),
  (.mono 139,(32 / 69)),
  (.mono 140,(32 / 69)),
  (.mono 156,(19 / 69)),
  (.mono 157,(19 / 69)),
  (.mono 158,(8 / 69)),
  (.unit 159,(1 / 23)),
  (.mono 164,(3 / 23)),
  (.mono 165,(3 / 23)),
  (.mono 166,(3 / 23)),
  (.mono 167,(3 / 23)),
  (.mono 168,(3 / 23)),
  (.mono 169,(3 / 23)),
  (.mono 170,(3 / 23)),
  (.mono 171,(3 / 23)),
  (.mono 172,(3 / 23)),
  (.mono 173,(3 / 23)),
  (.mono 174,(3 / 23)),
  (.mono 175,(3 / 23)),
  (.unit 225,(19 / 69)),
  (.unit 226,(7 / 23)),
  (.window 0 1 [139, 139, 139, 139, 164],(3 / 23)),
  (.window 2 0 [0, 0, 88],(2 / 69)),
  (.window 1 0 [0, 0, 156],(19 / 69)),
  (.window 0 1 [0, 70, 71],(11 / 69)),
  (.window 1 0 [3, 72, 72],(16 / 69)),
  (.window 0 1 [88, 88, 88, 160],(1 / 23))
]

theorem typed072_069_088_verified : Verified ⟨72,69,88⟩ 227 typed072_069_088Rows := by
  decide +kernel

theorem typed072_069_088_upper {F : ℝ→ℝ} (p : Profile ⟨72,69,88⟩ F) : F (37/9)≤1 :=
  bound typed072_069_088_verified p

def typed072_069_089Rows : List (Row×ℚ) := [
  (.mono 87,(1 / 32)),
  (.mono 88,(1 / 32)),
  (.mono 136,(3 / 16)),
  (.mono 137,(3 / 16)),
  (.mono 156,(1 / 96)),
  (.mono 157,(1 / 96)),
  (.mono 167,(3 / 32)),
  (.mono 168,(3 / 32)),
  (.mono 169,(3 / 32)),
  (.mono 170,(3 / 32)),
  (.mono 171,(3 / 32)),
  (.mono 172,(3 / 32)),
  (.mono 173,(3 / 32)),
  (.mono 174,(3 / 32)),
  (.mono 175,(3 / 32)),
  (.mono 176,(1 / 16)),
  (.mono 177,(1 / 16)),
  (.unit 225,(19 / 96)),
  (.unit 226,(19 / 96)),
  (.window 0 1 [138, 138, 138, 138, 167],(3 / 32)),
  (.window 2 0 [0, 0, 89],(9 / 32)),
  (.window 1 1 [0, 0, 69],(1 / 48)),
  (.window 1 0 [0, 0, 156],(1 / 96)),
  (.window 0 1 [0, 0, 136],(3 / 16)),
  (.window 0 1 [87, 89, 89, 158],(1 / 32))
]

theorem typed072_069_089_verified : Verified ⟨72,69,89⟩ 227 typed072_069_089Rows := by
  decide +kernel

theorem typed072_069_089_upper {F : ℝ→ℝ} (p : Profile ⟨72,69,89⟩ F) : F (37/9)≤1 :=
  bound typed072_069_089_verified p

def typed072_070_072Rows : List (Row×ℚ) := [
  (.unit 0,(6 / 7)),
  (.unit 1,(2 / 7)),
  (.unit 2,(2 / 7)),
  (.unit 3,(2 / 7)),
  (.unit 4,(2 / 7)),
  (.unit 5,(2 / 7)),
  (.unit 6,(2 / 7)),
  (.unit 7,(2 / 7)),
  (.unit 8,(3 / 14)),
  (.unit 9,(3 / 14)),
  (.unit 143,(1 / 7)),
  (.unit 152,(2 / 7)),
  (.unit 153,(2 / 7)),
  (.unit 154,(1 / 7)),
  (.unit 155,(1 / 7)),
  (.unit 156,(1 / 7)),
  (.unit 157,(1 / 7)),
  (.unit 158,(1 / 7)),
  (.unit 223,(5 / 7)),
  (.unit 224,(2 / 3)),
  (.unit 225,(2 / 3)),
  (.plateau 213,(3 / 7)),
  (.plateau 214,(5 / 7)),
  (.plateau 215,(5 / 7)),
  (.plateau 216,(5 / 7)),
  (.plateau 217,(5 / 7)),
  (.plateau 218,(5 / 7)),
  (.plateau 219,(5 / 7)),
  (.plateau 220,(5 / 7)),
  (.plateau 221,(5 / 7)),
  (.plateau 222,(5 / 7)),
  (.window 0 1 [141, 141, 141, 154, 159],(1 / 7)),
  (.window 0 1 [72, 72, 72, 224],(1 / 21)),
  (.window 1 0 [1, 1, 144],(2 / 7)),
  (.window 1 0 [10, 71, 71],(3 / 14)),
  (.window 0 1 [8, 71, 71],(1 / 14)),
  (.window 0 1 [0, 80, 80],(1 / 7))
]

theorem typed072_070_072_verified : Verified ⟨72,70,72⟩ 226 typed072_070_072Rows := by
  decide +kernel

theorem typed072_070_072_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,72⟩ F) : F (37/9)≤1 :=
  bound typed072_070_072_verified p

def typed072_070_073Rows : List (Row×ℚ) := [
  (.unit 0,(13 / 111)),
  (.unit 1,(13 / 111)),
  (.unit 2,(13 / 111)),
  (.unit 3,(13 / 111)),
  (.unit 4,(13 / 111)),
  (.unit 5,(13 / 111)),
  (.unit 6,(11 / 111)),
  (.unit 7,(11 / 111)),
  (.unit 8,(11 / 111)),
  (.unit 9,(11 / 111)),
  (.unit 10,(11 / 111)),
  (.unit 11,(11 / 111)),
  (.unit 12,(11 / 111)),
  (.unit 70,(22 / 111)),
  (.unit 73,(20 / 111)),
  (.unit 74,(20 / 111)),
  (.unit 75,(20 / 111)),
  (.unit 83,(11 / 111)),
  (.unit 84,(11 / 111)),
  (.unit 85,(11 / 111)),
  (.unit 86,(11 / 111)),
  (.mono 143,(22 / 111)),
  (.unit 149,(22 / 111)),
  (.unit 150,(22 / 111)),
  (.unit 151,(22 / 111)),
  (.unit 152,(22 / 111)),
  (.mono 153,(1 / 37)),
  (.mono 154,(1 / 37)),
  (.mono 155,(1 / 37)),
  (.mono 156,(11 / 111)),
  (.unit 210,(4 / 111)),
  (.unit 211,(4 / 111)),
  (.unit 212,(4 / 111)),
  (.unit 222,(67 / 111)),
  (.unit 223,(67 / 111)),
  (.unit 224,(67 / 111)),
  (.unit 225,(67 / 111)),
  (.plateau 213,(26 / 37)),
  (.plateau 214,(26 / 37)),
  (.plateau 215,(26 / 37)),
  (.plateau 216,(26 / 37)),
  (.plateau 217,(26 / 37)),
  (.plateau 218,(26 / 37)),
  (.plateau 219,(26 / 37)),
  (.plateau 220,(26 / 37)),
  (.plateau 221,(26 / 37)),
  (.window 1 0 [140, 143, 143, 156, 156],(4 / 111)),
  (.window 0 1 [0, 0, 153],(25 / 111)),
  (.window 1 0 [0, 73, 73],(26 / 111)),
  (.window 1 0 [6, 70, 70],(2 / 111)),
  (.window 1 0 [13, 143, 143, 143],(11 / 111)),
  (.window 1 0 [87, 143, 143, 143, 222],(11 / 111)),
  (.window 0 1 [0, 71, 76],(22 / 111))
]

theorem typed072_070_073_verified : Verified ⟨72,70,73⟩ 226 typed072_070_073Rows := by
  decide +kernel

theorem typed072_070_073_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,73⟩ F) : F (37/9)≤1 :=
  bound typed072_070_073_verified p

def typed072_070_074Rows : List (Row×ℚ) := [
  (.unit 0,(3 / 10)),
  (.unit 1,(3 / 10)),
  (.unit 70,(7 / 20)),
  (.unit 71,(7 / 20)),
  (.unit 76,(3 / 10)),
  (.unit 77,(3 / 10)),
  (.unit 78,(1 / 4)),
  (.unit 79,(3 / 20)),
  (.mono 139,(1 / 5)),
  (.mono 140,(1 / 2)),
  (.mono 141,(1 / 2)),
  (.mono 142,(3 / 20)),
  (.mono 143,(3 / 20)),
  (.mono 152,(1 / 4)),
  (.mono 153,(3 / 20)),
  (.unit 221,(7 / 10)),
  (.unit 222,(7 / 10)),
  (.unit 223,(7 / 10)),
  (.unit 224,(7 / 10)),
  (.unit 225,(7 / 10)),
  (.plateau 213,(1 / 5)),
  (.plateau 214,(1 / 2)),
  (.plateau 215,(1 / 2)),
  (.plateau 216,(1 / 2)),
  (.plateau 217,(1 / 2)),
  (.plateau 218,(7 / 10)),
  (.plateau 219,(7 / 10)),
  (.plateau 220,(7 / 10)),
  (.window 0 1 [139, 139, 152, 152, 152],(1 / 10)),
  (.window 1 0 [0, 72, 74],(7 / 20)),
  (.window 0 1 [0, 2, 140],(3 / 10)),
  (.window 0 1 [0, 78, 80],(1 / 20)),
  (.window 0 1 [79, 80, 144, 144],(1 / 10))
]

theorem typed072_070_074_verified : Verified ⟨72,70,74⟩ 226 typed072_070_074Rows := by
  decide +kernel

theorem typed072_070_074_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,74⟩ F) : F (37/9)≤1 :=
  bound typed072_070_074_verified p

def typed072_070_075Rows : List (Row×ℚ) := [
  (.unit 0,(1 / 44)),
  (.mono 67,(7 / 22)),
  (.mono 68,(7 / 22)),
  (.mono 69,(7 / 22)),
  (.mono 70,(1 / 44)),
  (.mono 138,(9 / 44)),
  (.mono 139,(9 / 44)),
  (.mono 140,(2 / 11)),
  (.mono 141,(2 / 11)),
  (.unit 142,(3 / 22)),
  (.unit 143,(3 / 22)),
  (.unit 144,(3 / 22)),
  (.unit 145,(7 / 44)),
  (.unit 150,(27 / 88)),
  (.unit 151,(9 / 88)),
  (.unit 152,(9 / 88)),
  (.unit 153,(9 / 88)),
  (.unit 154,(9 / 88)),
  (.unit 220,(1 / 22)),
  (.unit 221,(1 / 22)),
  (.unit 222,(1 / 22)),
  (.unit 223,(1 / 22)),
  (.unit 224,(1 / 22)),
  (.unit 225,(3 / 8)),
  (.plateau 213,(9 / 44)),
  (.plateau 214,(9 / 44)),
  (.plateau 215,(9 / 44)),
  (.plateau 216,(4 / 11)),
  (.plateau 217,(4 / 11)),
  (.plateau 218,(4 / 11)),
  (.plateau 219,(4 / 11)),
  (.window 0 1 [138, 138, 151, 151, 155],(9 / 88)),
  (.window 1 0 [1, 70, 75],(1 / 44)),
  (.window 0 1 [67, 75, 75, 220],(7 / 22)),
  (.window 0 1 [0, 0, 150],(29 / 88)),
  (.window 1 0 [0, 0, 146],(7 / 44))
]

theorem typed072_070_075_verified : Verified ⟨72,70,75⟩ 226 typed072_070_075Rows := by
  decide +kernel

theorem typed072_070_075_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,75⟩ F) : F (37/9)≤1 :=
  bound typed072_070_075_verified p

def typed072_070_079Rows : List (Row×ℚ) := [
  (.unit 0,(3 / 35)),
  (.unit 1,(3 / 35)),
  (.unit 2,(3 / 35)),
  (.unit 3,(3 / 35)),
  (.unit 4,(3 / 35)),
  (.mono 67,(6 / 35)),
  (.mono 68,(6 / 35)),
  (.mono 69,(6 / 35)),
  (.mono 75,(17 / 70)),
  (.mono 76,(17 / 70)),
  (.mono 77,(39 / 140)),
  (.mono 78,(39 / 140)),
  (.unit 79,(1 / 20)),
  (.unit 80,(1 / 20)),
  (.mono 82,(19 / 280)),
  (.mono 83,(19 / 280)),
  (.unit 84,(1 / 56)),
  (.unit 85,(1 / 56)),
  (.mono 134,(19 / 140)),
  (.mono 135,(19 / 140)),
  (.mono 136,(19 / 140)),
  (.mono 145,(3 / 70)),
  (.mono 146,(3 / 70)),
  (.mono 147,(29 / 70)),
  (.mono 148,(29 / 70)),
  (.unit 151,(1 / 20)),
  (.unit 152,(33 / 280)),
  (.unit 153,(33 / 280)),
  (.mono 154,(1 / 56)),
  (.mono 155,(1 / 56)),
  (.unit 220,(19 / 140)),
  (.unit 221,(19 / 140)),
  (.unit 222,(19 / 140)),
  (.unit 223,(19 / 140)),
  (.unit 224,(59 / 140)),
  (.unit 225,(59 / 140)),
  (.plateau 213,(19 / 140)),
  (.plateau 214,(19 / 140)),
  (.plateau 215,(19 / 140)),
  (.gap 216 true,(19 / 140)),
  (.gap 217 true,(19 / 140)),
  (.gap 218 true,(19 / 140)),
  (.gap 219 true,(19 / 140)),
  (.window 0 1 [134, 147, 147, 147, 154],(19 / 140)),
  (.window 1 0 [0, 67, 79],(6 / 35)),
  (.window 0 1 [0, 0, 145],(2 / 7)),
  (.window 1 0 [0, 81, 82],(1 / 20)),
  (.window 1 0 [82, 86, 137, 137],(1 / 56)),
  (.window 1 0 [0, 75, 75],(17 / 140)),
  (.window 1 0 [77, 79, 79, 207],(1 / 28)),
  (.window 0 1 [5, 70, 70],(3 / 35))
]

theorem typed072_070_079_verified : Verified ⟨72,70,79⟩ 226 typed072_070_079Rows := by
  decide +kernel

theorem typed072_070_079_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,79⟩ F) : F (37/9)≤1 :=
  bound typed072_070_079_verified p

def typed072_070_080Rows : List (Row×ℚ) := [
  (.mono 66,(1 / 3)),
  (.mono 67,(1 / 3)),
  (.mono 68,(1 / 3)),
  (.mono 69,(1 / 3)),
  (.unit 70,(1 / 3)),
  (.unit 71,(1 / 3)),
  (.unit 80,(1 / 3)),
  (.unit 81,(1 / 3)),
  (.unit 82,(1 / 3)),
  (.mono 144,(3 / 20)),
  (.mono 145,(3 / 20)),
  (.mono 146,(5 / 12)),
  (.mono 147,(5 / 12)),
  (.mono 148,(5 / 12)),
  (.mono 149,(5 / 12)),
  (.mono 150,(5 / 12)),
  (.mono 151,(5 / 12)),
  (.mono 152,(1 / 12)),
  (.unit 153,(1 / 4)),
  (.unit 154,(1 / 4)),
  (.unit 155,(1 / 4)),
  (.unit 224,(3 / 20)),
  (.unit 225,(3 / 20)),
  (.window 0 1 [144, 146, 146, 146, 146],(3 / 20)),
  (.window 1 0 [0, 0, 156],(1 / 4)),
  (.window 1 0 [0, 83, 83],(1 / 6)),
  (.window 0 1 [0, 66, 72],(1 / 3))
]

theorem typed072_070_080_verified : Verified ⟨72,70,80⟩ 226 typed072_070_080Rows := by
  decide +kernel

theorem typed072_070_080_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,80⟩ F) : F (37/9)≤1 :=
  bound typed072_070_080_verified p

def typed072_070_081Rows : List (Row×ℚ) := [
  (.mono 65,(1 / 3)),
  (.mono 66,(1 / 3)),
  (.mono 67,(1 / 3)),
  (.mono 68,(1 / 3)),
  (.mono 69,(1 / 3)),
  (.unit 70,(1 / 3)),
  (.unit 71,(1 / 3)),
  (.unit 81,(1 / 3)),
  (.unit 82,(1 / 3)),
  (.unit 83,(1 / 3)),
  (.mono 145,(3 / 5)),
  (.mono 146,(4 / 15)),
  (.mono 147,(5 / 12)),
  (.mono 148,(5 / 12)),
  (.mono 149,(5 / 12)),
  (.mono 150,(5 / 12)),
  (.mono 151,(5 / 12)),
  (.mono 152,(5 / 12)),
  (.mono 153,(1 / 12)),
  (.unit 154,(1 / 4)),
  (.unit 155,(1 / 4)),
  (.window 0 1 [145, 145, 145, 145, 147],(3 / 20)),
  (.window 1 0 [0, 0, 156],(1 / 4)),
  (.window 1 0 [0, 84, 84],(1 / 6)),
  (.window 0 1 [0, 65, 72],(1 / 3))
]

theorem typed072_070_081_verified : Verified ⟨72,70,81⟩ 226 typed072_070_081Rows := by
  decide +kernel

theorem typed072_070_081_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,81⟩ F) : F (37/9)≤1 :=
  bound typed072_070_081_verified p

def typed072_070_082Rows : List (Row×ℚ) := [
  (.unit 0,(165 / 238)),
  (.unit 1,(165 / 238)),
  (.unit 2,(165 / 238)),
  (.unit 3,(29 / 238)),
  (.unit 4,(29 / 238)),
  (.unit 5,(29 / 238)),
  (.mono 76,(5 / 238)),
  (.mono 77,(5 / 238)),
  (.mono 78,(5 / 238)),
  (.mono 79,(5 / 238)),
  (.mono 80,(5 / 238)),
  (.mono 81,(5 / 238)),
  (.unit 143,(4 / 7)),
  (.mono 150,(1 / 7)),
  (.mono 151,(1 / 7)),
  (.mono 152,(1 / 7)),
  (.mono 153,(1 / 7)),
  (.mono 154,(1 / 7)),
  (.mono 155,(1 / 7)),
  (.mono 156,(1 / 7)),
  (.mono 157,(1 / 7)),
  (.mono 202,(4 / 119)),
  (.mono 203,(4 / 119)),
  (.mono 204,(4 / 119)),
  (.mono 205,(4 / 119)),
  (.mono 206,(4 / 119)),
  (.mono 207,(4 / 119)),
  (.mono 208,(4 / 119)),
  (.mono 209,(4 / 119)),
  (.window 0 1 [144, 144, 144, 144, 150],(1 / 7)),
  (.window 1 0 [6, 70, 70],(29 / 238)),
  (.window 1 0 [70, 210, 210, 210, 210, 210, 210],(5 / 119)),
  (.window 1 0 [3, 3, 140],(2 / 7)),
  (.window 1 0 [0, 73, 73],(2 / 7)),
  (.window 0 1 [0, 76, 76],(5 / 238)),
  (.window 0 1 [76, 76, 76, 202],(4 / 119))
]

theorem typed072_070_082_verified : Verified ⟨72,70,82⟩ 226 typed072_070_082Rows := by
  decide +kernel

theorem typed072_070_082_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,82⟩ F) : F (37/9)≤1 :=
  bound typed072_070_082_verified p

def typed072_070_083Rows : List (Row×ℚ) := [
  (.unit 0,(19 / 41)),
  (.unit 1,(31 / 82)),
  (.unit 70,(12 / 41)),
  (.unit 71,(31 / 82)),
  (.mono 77,(7 / 82)),
  (.mono 78,(7 / 82)),
  (.mono 79,(7 / 82)),
  (.mono 80,(7 / 82)),
  (.mono 81,(7 / 82)),
  (.mono 82,(7 / 82)),
  (.unit 83,(13 / 82)),
  (.unit 84,(13 / 164)),
  (.unit 85,(13 / 164)),
  (.unit 86,(13 / 164)),
  (.unit 87,(13 / 164)),
  (.unit 142,(26 / 41)),
  (.mono 146,(7 / 82)),
  (.mono 153,(13 / 82)),
  (.mono 154,(13 / 164)),
  (.mono 155,(13 / 164)),
  (.mono 156,(13 / 164)),
  (.mono 157,(13 / 164)),
  (.unit 225,(5 / 41)),
  (.gap 216 true,(7 / 82)),
  (.gap 217 true,(7 / 82)),
  (.gap 218 true,(7 / 82)),
  (.gap 219 true,(7 / 82)),
  (.window 0 1 [143, 143, 143, 143, 153],(13 / 82)),
  (.window 1 0 [1, 1, 220, 220],(7 / 164)),
  (.window 1 0 [0, 0, 146],(7 / 82)),
  (.window 0 1 [0, 0, 142],(5 / 41)),
  (.window 1 0 [0, 84, 88],(13 / 164)),
  (.window 1 0 [0, 77, 77],(7 / 164)),
  (.window 1 0 [2, 72, 72],(31 / 82))
]

theorem typed072_070_083_verified : Verified ⟨72,70,83⟩ 226 typed072_070_083Rows := by
  decide +kernel

theorem typed072_070_083_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,83⟩ F) : F (37/9)≤1 :=
  bound typed072_070_083_verified p

def typed072_070_084Rows : List (Row×ℚ) := [
  (.unit 0,(1 / 4)),
  (.unit 1,(1 / 4)),
  (.unit 70,(1 / 4)),
  (.unit 71,(1 / 4)),
  (.mono 153,(5 / 24)),
  (.unit 154,(1 / 8)),
  (.unit 155,(1 / 8)),
  (.unit 223,(5 / 24)),
  (.unit 224,(3 / 8)),
  (.unit 225,(3 / 8)),
  (.window 0 1 [142, 142, 142, 142, 156],(1 / 8)),
  (.window 1 1 [0, 0, 70],(1 / 6)),
  (.window 1 0 [0, 0, 153],(5 / 24)),
  (.window 1 0 [2, 72, 72],(1 / 4))
]

theorem typed072_070_084_verified : Verified ⟨72,70,84⟩ 226 typed072_070_084Rows := by
  decide +kernel

theorem typed072_070_084_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,84⟩ F) : F (37/9)≤1 :=
  bound typed072_070_084_verified p

def typed072_070_085Rows : List (Row×ℚ) := [
  (.unit 0,(1 / 9)),
  (.unit 1,(1 / 9)),
  (.unit 2,(1 / 9)),
  (.unit 3,(1 / 9)),
  (.unit 4,(1 / 9)),
  (.unit 5,(1 / 9)),
  (.unit 6,(1 / 9)),
  (.unit 70,(1 / 9)),
  (.unit 71,(1 / 9)),
  (.unit 72,(1 / 9)),
  (.unit 73,(1 / 9)),
  (.mono 74,(1 / 9)),
  (.mono 75,(1 / 9)),
  (.mono 76,(1 / 9)),
  (.unit 140,(4 / 9)),
  (.unit 144,(2 / 9)),
  (.unit 155,(2 / 27)),
  (.unit 225,(7 / 27)),
  (.window 1 0 [0, 0, 156],(2 / 27)),
  (.window 2 0 [0, 0, 85],(2 / 9)),
  (.window 1 1 [0, 0, 70],(1 / 27)),
  (.window 0 1 [0, 141, 141, 145],(2 / 9)),
  (.window 1 0 [7, 74, 74],(1 / 9))
]

theorem typed072_070_085_verified : Verified ⟨72,70,85⟩ 226 typed072_070_085Rows := by
  decide +kernel

theorem typed072_070_085_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,85⟩ F) : F (37/9)≤1 :=
  bound typed072_070_085_verified p

def typed072_070_086Rows : List (Row×ℚ) := [
  (.unit 0,(1 / 27)),
  (.unit 1,(1 / 27)),
  (.unit 2,(1 / 27)),
  (.unit 3,(1 / 27)),
  (.unit 4,(1 / 27)),
  (.unit 5,(1 / 27)),
  (.unit 6,(1 / 27)),
  (.unit 7,(1 / 27)),
  (.unit 8,(1 / 27)),
  (.unit 9,(1 / 27)),
  (.unit 10,(1 / 27)),
  (.unit 11,(1 / 27)),
  (.mono 59,(2 / 27)),
  (.mono 60,(2 / 27)),
  (.mono 61,(2 / 27)),
  (.mono 62,(2 / 27)),
  (.mono 63,(2 / 27)),
  (.mono 64,(2 / 27)),
  (.mono 65,(2 / 27)),
  (.mono 66,(2 / 27)),
  (.mono 67,(2 / 27)),
  (.mono 68,(2 / 27)),
  (.mono 69,(2 / 27)),
  (.unit 70,(8 / 27)),
  (.mono 95,(1 / 27)),
  (.mono 96,(1 / 27)),
  (.mono 97,(1 / 27)),
  (.unit 129,(2 / 27)),
  (.mono 140,(7 / 27)),
  (.mono 156,(1 / 27)),
  (.mono 162,(1 / 27)),
  (.mono 163,(1 / 27)),
  (.mono 164,(1 / 27)),
  (.mono 165,(1 / 27)),
  (.mono 166,(1 / 27)),
  (.mono 167,(1 / 27)),
  (.mono 168,(1 / 27)),
  (.mono 169,(1 / 27)),
  (.mono 170,(1 / 27)),
  (.mono 171,(1 / 27)),
  (.mono 172,(1 / 27)),
  (.mono 173,(1 / 27)),
  (.mono 174,(1 / 27)),
  (.mono 175,(1 / 27)),
  (.mono 176,(1 / 27)),
  (.mono 177,(1 / 27)),
  (.mono 178,(1 / 27)),
  (.mono 179,(1 / 27)),
  (.mono 180,(1 / 27)),
  (.unit 220,(2 / 27)),
  (.unit 221,(2 / 27)),
  (.unit 222,(2 / 27)),
  (.unit 223,(2 / 27)),
  (.unit 224,(2 / 27)),
  (.unit 225,(2 / 27)),
  (.gap 216 true,(2 / 27)),
  (.gap 217 true,(2 / 27)),
  (.gap 218 true,(2 / 27)),
  (.gap 219 true,(2 / 27)),
  (.window 0 1 [71, 95, 130, 130],(1 / 27)),
  (.window 0 1 [140, 140, 140, 140, 162],(1 / 27)),
  (.window 1 0 [0, 0, 156],(23 / 81)),
  (.window 1 1 [0, 0, 70],(16 / 81)),
  (.window 1 0 [71, 71, 71],(5 / 81)),
  (.window 1 0 [59, 71, 156, 156],(2 / 27)),
  (.window 0 1 [12, 140, 140, 140],(1 / 27))
]

theorem typed072_070_086_verified : Verified ⟨72,70,86⟩ 226 typed072_070_086Rows := by
  decide +kernel

theorem typed072_070_086_upper {F : ℝ→ℝ} (p : Profile ⟨72,70,86⟩ F) : F (37/9)≤1 :=
  bound typed072_070_086_verified p


end JSP000299.Certificates.CentralTyped
