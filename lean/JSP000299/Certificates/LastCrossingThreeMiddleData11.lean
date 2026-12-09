import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_96_97_140_141 : List (Row×ℚ) := [
  (.mass 192,(1)),
  (.window 0 [0, 94, 204, 204],(1)),
  (.mono 94 96,(1)),
  (.slice 190 192 [⟨(115/63),(155/84),false,1,1,0⟩],(1)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(2)),
  (.early 194 204,(2))]

theorem cover_84_96_97_140_141 : Covered ⟨84,96,97,140,141⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_140_141 : List (Row×ℚ) := [
  (.window 0 [99, 99, 99, 204],(1/8)),
  (.window 0 [0, 4, 151],(1/8)),
  (.window 0 [0, 0, 155],(1/8)),
  (.window 0 [0, 99, 204, 204],(1/4)),
  (.window 1 [10, 11, 108],(1/8)),
  (.slice 0 4 [],(3/8)),
  (.slice 4 10 [],(1/4)),
  (.slice 248 249 [],(1/4)),
  (.slice 10 11 [],(1/8)),
  (.slice 101 108 [],(1/8)),
  (.slice 150 155 [],(1/8)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(5/8)),
  (.early 196 204,(5/8))]

theorem cover_84_97_98_140_141 : Covered ⟨84,97,98,140,141⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_141_142 : List (Row×ℚ) := [
  (.mass 192,(1)),
  (.window 0 [0, 96, 203, 203],(1)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(2)),
  (.early 194 203,(2))]

theorem cover_84_96_97_141_142 : Covered ⟨84,96,97,141,142⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_142_143 : List (Row×ℚ) := [
  (.mass 192,(1)),
  (.window 0 [0, 98, 202, 202],(1)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(1)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(1)),
  (.early 194 202,(2))]

theorem cover_84_96_97_142_143 : Covered ⟨84,96,97,142,143⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_141_142 : List (Row×ℚ) := [
  (.window 0 [7, 7, 141],(1/16)),
  (.window 0 [0, 0, 155],(3/16)),
  (.window 0 [99, 99, 99, 204],(1/8)),
  (.window 0 [0, 95, 203, 203],(1/4)),
  (.window 1 [0, 6, 106],(1/8)),
  (.slice 0 6 [],(1/4)),
  (.slice 192 196 [⟨(299/168),(115/63),false,1,1,0⟩],(1/4)),
  (.slice 6 7 [],(1/8)),
  (.slice 104 106 [],(1/8)),
  (.slice 203 204 [],(1/8)),
  (.mono 95 97,(1/4)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(3/8)),
  (.slice 141 147 [],(1/16)),
  (.slice 238 247 [⟨(211/168),(23/18),false,1,0,1⟩],(1/16)),
  (.slice 147 155 [],(3/16)),
  (.slice 247 249 [],(3/16)),
  (.early 196 203,(5/8))]

theorem cover_84_97_98_141_142 : Covered ⟨84,97,98,141,142⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_142_143 : List (Row×ℚ) := [
  (.window 0 [99, 99, 151, 152],(1/10)),
  (.window 1 [0, 0, 110],(1/5)),
  (.window 0 [0, 13, 142],(1/5)),
  (.window 0 [0, 97, 202, 202],(1/5)),
  (.slice 0 13 [],(1/5)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(1/5)),
  (.slice 142 151 [],(1/5)),
  (.slice 194 196 [⟨(299/168),(227/126),false,1,1,0⟩],(1/5)),
  (.slice 239 248 [⟨(209/168),(319/252),false,1,0,1⟩],(1/5)),
  (.slice 151 152 [],(1/10)),
  (.slice 248 249 [],(3/10)),
  (.early 196 202,(2/5))]

theorem cover_84_97_98_142_143 : Covered ⟨84,97,98,142,143⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_143_144 : List (Row×ℚ) := [
  (.mass 186,(3/43)),
  (.window 0 [190, 201, 201, 201, 201, 201],(1/86)),
  (.slice 186 188 [],(3/43)),
  (.early 188 190,(3/43)),
  (.early 190 201,(5/86))]

theorem cover_84_93_94_143_144 : Covered ⟨84,93,94,143,144⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_143_144 : List (Row×ℚ) := [
  (.mass 188,(5/4)),
  (.window 0 [0, 0, 158],(1/4)),
  (.window 0 [0, 95, 95],(1/6)),
  (.window 0 [96, 188, 188, 188, 189],(1/3)),
  (.window 0 [5, 96, 201, 202],(1/6)),
  (.window 0 [3, 99, 201, 201],(1/6)),
  (.slice 0 3 [],(1/3)),
  (.slice 95 96 [],(1/3)),
  (.slice 3 5 [],(1/6)),
  (.slice 201 202 [],(1/6)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(2/3)),
  (.mono 96 97,(1/6)),
  (.mono 158 188,(1/4)),
  (.early 190 193,(1/2)),
  (.early 193 201,(2/3))]

theorem cover_84_94_95_143_144 : Covered ⟨84,94,95,143,144⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
