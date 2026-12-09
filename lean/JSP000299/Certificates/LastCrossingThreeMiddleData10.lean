import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_94_95_140_141 : List (Row×ℚ) := [
  (.mass 188,(1)),
  (.window 0 [0, 96, 204, 204],(1)),
  (.slice 94 96 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.slice 188 190 [],(1)),
  (.early 190 204,(2))]

theorem cover_84_94_95_140_141 : Covered ⟨84,94,95,140,141⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_141_142 : List (Row×ℚ) := [
  (.mass 186,(3/49)),
  (.window 0 [180, 203, 203, 203, 203, 203],(1/98)),
  (.mono 180 186,(1/98)),
  (.slice 186 188 [],(5/98)),
  (.early 188 203,(5/98))]

theorem cover_84_93_94_141_142 : Covered ⟨84,93,94,141,142⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_142_143 : List (Row×ℚ) := [
  (.mass 186,(3/44)),
  (.window 0 [185, 202, 202, 202, 202, 202],(1/88)),
  (.mono 185 186,(1/88)),
  (.slice 186 188 [],(5/88)),
  (.early 188 202,(5/88))]

theorem cover_84_93_94_142_143 : Covered ⟨84,93,94,142,143⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_141_142 : List (Row×ℚ) := [
  (.mass 188,(9/4)),
  (.window 0 [0, 0, 158],(1/4)),
  (.window 0 [96, 188, 188, 188, 189],(1/2)),
  (.window 0 [3, 95, 203, 203],(1/2)),
  (.slice 0 3 [],(1/2)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1/2)),
  (.slice 188 190 [],(1/2)),
  (.mono 96 97,(1/2)),
  (.mono 158 188,(1/4)),
  (.early 190 203,(1))]

theorem cover_84_94_95_141_142 : Covered ⟨84,94,95,141,142⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_142_143 : List (Row×ℚ) := [
  (.mass 188,(79/40)),
  (.window 0 [0, 0, 158],(3/8)),
  (.window 0 [184, 202, 202, 202, 202, 202],(1/10)),
  (.window 0 [0, 95, 95],(1/4)),
  (.window 0 [96, 188, 188, 188, 189],(1/2)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.slice 95 96 [],(1/2)),
  (.mono 158 184,(3/8)),
  (.mono 184 188,(19/40)),
  (.early 190 202,(1/2))]

theorem cover_84_94_95_142_143 : Covered ⟨84,94,95,142,143⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_140_141 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [0, 95, 204, 204],(1)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(2)),
  (.early 192 204,(2))]

theorem cover_84_95_96_140_141 : Covered ⟨84,95,96,140,141⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_141_142 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [0, 97, 203, 203],(1)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(1)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(1)),
  (.early 192 203,(2))]

theorem cover_84_95_96_141_142 : Covered ⟨84,95,96,141,142⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_142_143 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [3, 96, 202, 202],(1/2)),
  (.window 0 [1, 98, 202, 202],(1/2)),
  (.slice 0 1 [],(1)),
  (.slice 190 191 [⟨(103/56),(233/126),false,1,1,0⟩],(1)),
  (.slice 1 3 [],(1/2)),
  (.slice 191 192 [],(3/2)),
  (.early 192 193,(3/2)),
  (.early 193 202,(2))]

theorem cover_84_95_96_142_143 : Covered ⟨84,95,96,142,143⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
