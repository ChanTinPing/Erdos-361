import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_153_154 : List (Row×ℚ) := [
  (.mass 186,(1/3)),
  (.window 1 [0, 0, 99],(1/3)),
  (.window 0 [2, 159, 159, 186],(1/3)),
  (.slice 0 2 [],(1/3)),
  (.slice 95 99 [],(1/3)),
  (.slice 153 159 [],(2/3)),
  (.slice 252 253 [],(1))]

theorem cover_84_93_94_153_154 : Covered ⟨84,93,94,153,154⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_153_154)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_154_155 : List (Row×ℚ) := [
  (.mass 186,(1/3)),
  (.window 1 [0, 0, 98],(1/3)),
  (.window 0 [158, 158, 158, 186, 190],(1/6)),
  (.window 0 [0, 0, 159],(1/6)),
  (.slice 93 98 [],(1/3)),
  (.slice 154 158 [],(2/3)),
  (.slice 158 159 [],(1/6)),
  (.slice 186 188 [],(1/6)),
  (.slice 251 252 [],(1/2)),
  (.slice 252 253 [],(1)),
  (.early 188 190,(1/6))]

theorem cover_84_93_94_154_155 : Covered ⟨84,93,94,154,155⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_154_155)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_153_154 : List (Row×ℚ) := [
  (.window 1 [99, 99, 99, 148],(1/8)),
  (.window 0 [0, 0, 158],(7/24)),
  (.window 1 [0, 0, 99],(5/24)),
  (.slice 94 99 [⟨(251/84),(377/126),false,1,0,0⟩],(7/12)),
  (.mono 148 153,(1/8)),
  (.slice 153 158 [],(7/24))]

theorem cover_84_94_95_153_154 : Covered ⟨84,94,95,153,154⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_153_154)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_154_155 : List (Row×ℚ) := [
  (.window 1 [98, 98, 98, 150],(1/8)),
  (.window 0 [0, 0, 158],(7/24)),
  (.window 1 [0, 0, 98],(5/24)),
  (.slice 94 98 [⟨(251/84),(377/126),false,1,0,0⟩],(7/12)),
  (.mono 150 154,(1/8)),
  (.slice 154 158 [],(7/24))]

theorem cover_84_94_95_154_155 : Covered ⟨84,94,95,154,155⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_154_155)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_152_153 : List (Row×ℚ) := [
  (.window 1 [99, 99, 99, 149],(1/8)),
  (.window 0 [0, 0, 157],(7/24)),
  (.window 1 [0, 0, 100],(5/24)),
  (.slice 95 99 [⟨(499/168),(751/252),false,1,0,0⟩],(7/12)),
  (.slice 99 100 [],(5/24)),
  (.mono 149 152,(1/8)),
  (.slice 152 157 [],(7/24))]

theorem cover_84_95_96_152_153 : Covered ⟨84,95,96,152,153⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_152_153)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_153_154 : List (Row×ℚ) := [
  (.window 1 [98, 98, 98, 151],(1/8)),
  (.window 0 [0, 0, 157],(7/24)),
  (.window 1 [0, 0, 99],(5/24)),
  (.slice 95 98 [⟨(499/168),(751/252),false,1,0,0⟩],(7/12)),
  (.slice 98 99 [],(5/24)),
  (.mono 151 153,(1/8)),
  (.slice 153 157 [],(7/24))]

theorem cover_84_95_96_153_154 : Covered ⟨84,95,96,153,154⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_153_154)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_154_155 : List (Row×ℚ) := [
  (.window 1 [97, 97, 97, 153],(1/8)),
  (.window 0 [0, 0, 157],(7/24)),
  (.window 1 [0, 0, 98],(5/24)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(7/12)),
  (.slice 97 98 [],(5/24)),
  (.mono 153 154,(1/8)),
  (.slice 154 157 [],(7/24))]

theorem cover_84_95_96_154_155 : Covered ⟨84,95,96,154,155⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_154_155)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_152_153 : List (Row×ℚ) := [
  (.mass 192,(1/3)),
  (.window 1 [0, 0, 100],(1/3)),
  (.window 0 [0, 9, 152],(1/6)),
  (.window 0 [152, 152, 152, 194, 197],(1/6)),
  (.slice 0 9 [],(1/6)),
  (.slice 96 100 [⟨(62/21),(187/63),false,1,0,0⟩],(1/6)),
  (.slice 194 197 [],(1/6)),
  (.mono 100 105,(1/6)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(1/3)),
  (.slice 248 250 [⟨(8/7),(73/63),false,1,0,1⟩],(2/3))]

theorem cover_84_96_97_152_153 : Covered ⟨84,96,97,152,153⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_152_153)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
