import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_134_135 : List (Row×ℚ) := [
  (.mass 186,(7/247)),
  (.window 0 [220, 220, 220, 220, 220, 220, 221],(1/247)),
  (.slice 186 188 [],(7/247)),
  (.slice 210 220 [⟨(3/2),(8/5),true,1,0,0⟩],(7/247)),
  (.slice 220 221 [],(1/247)),
  (.early 188 210,(7/247))]

theorem cover_84_93_94_134_135 : Covered ⟨84,93,94,134,135⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_134_135 : List (Row×ℚ) := [
  (.mass 188,(7/232)),
  (.window 0 [220, 220, 220, 220, 220, 220, 220],(1/232)),
  (.slice 188 190 [],(7/232)),
  (.slice 210 220 [⟨(251/168),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(7/232)),
  (.early 190 210,(7/232))]

theorem cover_84_94_95_134_135 : Covered ⟨84,94,95,134,135⟩ :=
  covers_of_list (D:=252) (target:=false) (xs:=data_cover_84_94_95_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_135_136 : List (Row×ℚ) := [
  (.mass 186,(4)),
  (.window 0 [92, 95, 159, 159],(1/2)),
  (.window 0 [0, 203, 209, 219, 219],(1)),
  (.mono 92 93,(1/2)),
  (.mono 185 186,(1/2)),
  (.slice 93 95 [],(1/2)),
  (.mono 159 185,(1)),
  (.slice 186 188 [],(7/2)),
  (.slice 209 219 [⟨(379/252),(8/5),true,1,0,0⟩],(2)),
  (.slice 252 253 [],(1)),
  (.early 188 203,(4)),
  (.early 203 209,(3))]

theorem cover_84_93_94_135_136 : Covered ⟨84,93,94,135,136⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_136_137 : List (Row×ℚ) := [
  (.mass 186,(3/52)),
  (.window 0 [177, 186, 208, 208, 208, 208],(1/104)),
  (.mono 177 186,(1/104)),
  (.slice 186 188 [],(1/26)),
  (.early 188 208,(1/26))]

theorem cover_84_93_94_136_137 : Covered ⟨84,93,94,136,137⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_135_136 : List (Row×ℚ) := [
  (.mass 188,(10/3)),
  (.window 0 [0, 202, 209, 219, 219],(1)),
  (.window 0 [95, 96, 96, 219],(1/3)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.slice 95 96 [],(2/3)),
  (.slice 188 189 [],(10/3)),
  (.slice 189 190 [],(11/3)),
  (.slice 209 219 [⟨(379/252),(8/5),true,1,0,0⟩],(7/3)),
  (.early 190 202,(13/3)),
  (.early 202 209,(10/3))]

theorem cover_84_94_95_135_136 : Covered ⟨84,94,95,135,136⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_136_137 : List (Row×ℚ) := [
  (.mass 188,(5/12)),
  (.window 0 [0, 0, 158],(5/12)),
  (.window 0 [0, 203, 208, 219, 219],(1/6)),
  (.window 0 [95, 96, 96, 219],(1/3)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.slice 95 96 [],(2/3)),
  (.slice 208 219 [⟨(379/252),(8/5),true,1,0,0⟩],(2/3)),
  (.mono 158 188,(5/12)),
  (.slice 189 190 [],(1/3)),
  (.early 190 203,(1)),
  (.early 203 208,(5/6))]

theorem cover_84_94_95_136_137 : Covered ⟨84,94,95,136,137⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_134_135 : List (Row×ℚ) := [
  (.mass 190,(1/31)),
  (.window 0 [219, 220, 220, 220, 220, 220, 220],(1/217)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(1/31)),
  (.slice 210 219 [⟨(379/252),(8/5),true,1,0,0⟩],(1/31)),
  (.slice 219 220 [⟨(94/63),(3/2),false,2,0,0⟩,⟨(3/2),(379/252),true,1,0,0⟩],(6/217)),
  (.early 192 210,(1/31))]

theorem cover_84_95_96_134_135 : Covered ⟨84,95,96,134,135⟩ :=
  covers_of_list (D:=251) (target:=false) (xs:=data_cover_84_95_96_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_135_136 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [0, 0, 157],(1/3)),
  (.window 0 [0, 209, 209, 209, 221],(1/3)),
  (.window 0 [89, 97, 97, 220],(1/3)),
  (.mono 89 95,(1/3)),
  (.mono 157 184,(1/3)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(2/3)),
  (.slice 209 220 [⟨(94/63),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(2/3)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(1)),
  (.slice 220 221 [⟨(499/336),(94/63),false,2,0,0⟩],(1/3)),
  (.early 192 209,(5/3))]

theorem cover_84_95_96_135_136 : Covered ⟨84,95,96,135,136⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
