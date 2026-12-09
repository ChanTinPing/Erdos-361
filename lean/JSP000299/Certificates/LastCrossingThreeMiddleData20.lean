import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_94_95_149_150 : List (Row×ℚ) := [
  (.window 0 [95, 95, 157, 157],(1/8)),
  (.window 0 [0, 0, 158],(13/48)),
  (.window 0 [93, 189, 189, 189, 189],(1/16)),
  (.window 1 [3, 5, 102],(11/48)),
  (.slice 0 3 [],(11/24)),
  (.slice 154 157 [],(11/24)),
  (.slice 3 5 [],(11/48)),
  (.slice 95 102 [],(11/48)),
  (.slice 152 154 [],(11/48)),
  (.mono 93 94,(1/16)),
  (.mono 158 187,(1/16)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(23/48)),
  (.slice 251 252 [],(23/48)),
  (.slice 157 158 [],(5/24))]

theorem cover_84_94_95_149_150 : Covered ⟨84,94,95,149,150⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_149_150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_150_151 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 159],(1/2)),
  (.window 0 [94, 185, 185, 194, 194],(1)),
  (.slice 93 94 [],(1)),
  (.slice 186 187 [],(1)),
  (.mono 159 185,(1/2)),
  (.mono 185 186,(5/2)),
  (.slice 187 188 [],(2)),
  (.slice 252 253 [],(1/2)),
  (.early 188 194,(2))]

theorem cover_84_93_94_150_151 : Covered ⟨84,93,94,150,151⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_150_151)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_151_152 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 160],(1/2)),
  (.window 0 [94, 185, 185, 193, 193],(1)),
  (.slice 93 94 [],(1)),
  (.slice 186 187 [],(1)),
  (.mono 160 185,(1/2)),
  (.mono 185 186,(5/2)),
  (.slice 187 188 [],(2)),
  (.early 188 193,(2))]

theorem cover_84_93_94_151_152 : Covered ⟨84,93,94,151,152⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_151_152)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_150_151 : List (Row×ℚ) := [
  (.window 0 [0, 0, 158],(3/14)),
  (.window 0 [155, 155, 156, 189, 194],(1/14)),
  (.window 0 [95, 95, 157, 157],(1/14)),
  (.window 1 [5, 6, 96],(2/7)),
  (.slice 0 5 [],(4/7)),
  (.slice 5 6 [],(2/7)),
  (.slice 95 96 [],(2/7)),
  (.slice 246 249 [],(2/7)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(3/7)),
  (.slice 249 250 [],(3/7)),
  (.slice 155 156 [],(1/7)),
  (.slice 156 157 [],(5/14)),
  (.slice 157 158 [],(3/14)),
  (.slice 189 190 [],(1/14)),
  (.slice 250 251 [],(1/2)),
  (.slice 251 252 [],(9/14)),
  (.early 190 194,(1/14))]

theorem cover_84_94_95_150_151 : Covered ⟨84,94,95,150,151⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_150_151)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_151_152 : List (Row×ℚ) := [
  (.mass 188,(1/3)),
  (.window 1 [0, 0, 101],(1/3)),
  (.window 0 [0, 155, 156, 193],(1/3)),
  (.slice 94 101 [⟨(251/84),(377/126),false,1,0,0⟩],(1/3)),
  (.slice 155 156 [],(1/3)),
  (.slice 188 190 [],(1/3)),
  (.slice 249 250 [],(1/3)),
  (.slice 151 155 [],(2/3)),
  (.slice 250 252 [],(2/3)),
  (.early 190 193,(1/3))]

theorem cover_84_94_95_151_152 : Covered ⟨84,94,95,151,152⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_151_152)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_149_150 : List (Row×ℚ) := [
  (.window 0 [0, 0, 157],(13/66)),
  (.window 1 [0, 0, 103],(7/44)),
  (.window 0 [97, 149, 149, 149],(1/11)),
  (.window 0 [148, 155, 155, 195, 195],(1/22)),
  (.window 1 [6, 9, 101],(19/132)),
  (.slice 0 6 [],(19/66)),
  (.slice 6 9 [],(19/132)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(13/33)),
  (.slice 97 101 [],(10/33)),
  (.slice 101 103 [],(7/44)),
  (.mono 148 149,(1/22)),
  (.slice 155 157 [],(7/132)),
  (.mono 157 158,(19/132)),
  (.slice 243 244 [⟨(76/63),(17/14),false,1,0,1⟩],(1/22)),
  (.slice 244 250 [⟨(67/56),(76/63),false,1,0,1⟩],(7/22)),
  (.slice 250 251 [],(73/132)),
  (.early 192 195,(1/11))]

theorem cover_84_95_96_149_150 : Covered ⟨84,95,96,149,150⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_149_150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_150_151 : List (Row×ℚ) := [
  (.window 1 [101, 101, 101, 145],(1/8)),
  (.window 0 [0, 0, 157],(7/24)),
  (.window 1 [0, 0, 102],(5/24)),
  (.slice 95 101 [⟨(499/168),(751/252),false,1,0,0⟩],(7/12)),
  (.slice 101 102 [],(5/24)),
  (.mono 145 150,(1/8)),
  (.slice 150 157 [],(7/24))]

theorem cover_84_95_96_150_151 : Covered ⟨84,95,96,150,151⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_150_151)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_151_152 : List (Row×ℚ) := [
  (.window 1 [100, 100, 100, 147],(1/8)),
  (.window 0 [0, 0, 157],(7/24)),
  (.window 1 [0, 0, 101],(5/24)),
  (.slice 95 100 [⟨(499/168),(751/252),false,1,0,0⟩],(7/12)),
  (.slice 100 101 [],(5/24)),
  (.mono 147 151,(1/8)),
  (.slice 151 157 [],(7/24))]

theorem cover_84_95_96_151_152 : Covered ⟨84,95,96,151,152⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_151_152)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
