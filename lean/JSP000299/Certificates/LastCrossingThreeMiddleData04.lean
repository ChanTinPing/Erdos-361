import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_95_96_139_140 : List (Row×ℚ) := [
  (.window 0 [0, 0, 157],(1/7)),
  (.window 0 [0, 97, 97],(2/7)),
  (.window 0 [0, 93, 205, 205],(3/7)),
  (.mono 93 95,(3/7)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(4/7)),
  (.mono 157 188,(1/7)),
  (.slice 188 192 [⟨(103/56),(13/7),false,1,1,0⟩],(2/7)),
  (.early 192 205,(6/7))]

theorem cover_84_95_96_139_140 : Covered ⟨84,95,96,139,140⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_137_138 : List (Row×ℚ) := [
  (.mass 192,(2/9)),
  (.window 0 [0, 0, 156],(1/3)),
  (.window 0 [0, 88, 207, 207],(1/3)),
  (.window 0 [98, 98, 98, 208],(2/9)),
  (.mono 88 96,(1/3)),
  (.mono 156 184,(1/3)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(2/3)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(2/9)),
  (.slice 207 208 [],(2/9)),
  (.early 194 207,(8/9))]

theorem cover_84_96_97_137_138 : Covered ⟨84,96,97,137,138⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_194_195_274_275 : List (Row×ℚ) := [
  (.mass 388,(2/9)),
  (.window 0 [0, 0, 310],(1/3)),
  (.window 0 [0, 171, 415, 415],(1/3)),
  (.window 0 [192, 197, 197, 415],(2/9)),
  (.mono 171 192,(1/3)),
  (.mono 310 365,(1/3)),
  (.mono 192 194,(5/9)),
  (.slice 194 197 [⟨(1481/504),(745/252),false,1,0,0⟩],(4/9)),
  (.slice 388 391 [⟨(899/504),(227/126),false,1,1,0⟩],(4/9)),
  (.slice 386 388 [⟨(227/126),(457/252),false,1,1,0⟩],(2/9)),
  (.early 391 415,(8/9))]

theorem cover_168_194_195_274_275 : Covered ⟨168,194,195,274,275⟩ :=
  covers_of_list (D:=497) (target:=true) (xs:=data_cover_168_194_195_274_275)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_194_195_275_276 : List (Row×ℚ) := [
  (.mass 388,(2/9)),
  (.window 0 [0, 0, 310],(1/3)),
  (.window 0 [0, 173, 414, 414],(1/3)),
  (.window 0 [193, 197, 197, 414],(2/9)),
  (.mono 173 193,(1/3)),
  (.mono 310 367,(1/3)),
  (.mono 193 194,(5/9)),
  (.slice 194 197 [⟨(1481/504),(745/252),false,1,0,0⟩],(4/9)),
  (.slice 388 391 [⟨(899/504),(227/126),false,1,1,0⟩],(4/9)),
  (.slice 387 388 [⟨(227/126),(911/504),false,1,1,0⟩],(2/9)),
  (.early 391 414,(8/9))]

theorem cover_168_194_195_275_276 : Covered ⟨168,194,195,275,276⟩ :=
  covers_of_list (D:=497) (target:=true) (xs:=data_cover_168_194_195_275_276)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_274_275 : List (Row×ℚ) := [
  (.window 0 [0, 0, 309],(3/7)),
  (.window 0 [187, 199, 199, 415],(2/7)),
  (.window 0 [0, 170, 415, 415],(1/7)),
  (.mono 170 187,(1/7)),
  (.mono 187 195,(3/7)),
  (.mono 309 365,(3/7)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(4/7)),
  (.mono 365 382,(2/7)),
  (.early 394 415,(4/7))]

theorem cover_168_195_196_274_275 : Covered ⟨168,195,196,274,275⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_274_275)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_275_276 : List (Row×ℚ) := [
  (.window 0 [0, 0, 309],(4/15)),
  (.window 1 [0, 33, 205],(1/15)),
  (.window 0 [0, 9, 300],(1/15)),
  (.window 0 [188, 199, 199, 414],(1/5)),
  (.window 0 [0, 172, 414, 414],(1/5)),
  (.slice 0 9 [],(2/15)),
  (.slice 495 496 [],(2/15)),
  (.slice 9 33 [],(1/15)),
  (.slice 204 205 [],(1/15)),
  (.slice 275 300 [],(1/15)),
  (.slice 308 309 [],(1/15)),
  (.slice 480 495 [],(1/15)),
  (.mono 172 188,(1/5)),
  (.mono 309 367,(1/5)),
  (.mono 188 195,(2/5)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(2/5)),
  (.slice 383 394 [⟨(445/252),(923/504),false,1,1,0⟩],(1/5)),
  (.early 394 414,(3/5))]

theorem cover_168_195_196_275_276 : Covered ⟨168,195,196,275,276⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_275_276)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_138_139 : List (Row×ℚ) := [
  (.window 0 [0, 95, 95],(1/7)),
  (.window 0 [0, 0, 156],(2/7)),
  (.window 0 [0, 90, 206, 206],(2/7)),
  (.window 0 [98, 98, 98, 208],(1/7)),
  (.mono 90 95,(2/7)),
  (.mono 156 186,(2/7)),
  (.mono 95 96,(4/7)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(3/7)),
  (.slice 191 194 [⟨(38/21),(463/252),false,1,1,0⟩],(2/7)),
  (.slice 206 208 [],(1/7)),
  (.early 194 206,(5/7))]

theorem cover_84_96_97_138_139 : Covered ⟨84,96,97,138,139⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_139_140 : List (Row×ℚ) := [
  (.mass 192,(1)),
  (.window 0 [0, 98, 205, 205],(1)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(1)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(1)),
  (.early 194 205,(2))]

theorem cover_84_96_97_139_140 : Covered ⟨84,96,97,139,140⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
