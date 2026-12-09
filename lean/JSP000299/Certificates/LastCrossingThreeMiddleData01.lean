import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_95_96_136_137 : List (Row×ℚ) := [
  (.window 0 [0, 0, 157],(3/7)),
  (.window 0 [89, 97, 97, 220],(2/7)),
  (.window 0 [0, 87, 208, 208],(1/7)),
  (.mono 87 89,(1/7)),
  (.mono 89 95,(3/7)),
  (.mono 157 182,(3/7)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(4/7)),
  (.mono 182 184,(2/7)),
  (.slice 208 220 [⟨(94/63),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(2/7)),
  (.early 192 208,(4/7))]

theorem cover_84_95_96_136_137 : Covered ⟨84,95,96,136,137⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_134_135 : List (Row×ℚ) := [
  (.mass 192,(1)),
  (.window 0 [0, 95, 95],(1/2)),
  (.window 0 [0, 206, 210, 210, 221],(1/2)),
  (.mono 95 96,(1)),
  (.slice 191 192 [⟨(115/63),(463/252),false,1,1,0⟩],(1)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(2)),
  (.slice 210 221 [⟨(373/252),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/2)),
  (.early 194 206,(2)),
  (.early 206 210,(3/2))]

theorem cover_84_96_97_134_135 : Covered ⟨84,96,97,134,135⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_194_195_268_269 : List (Row×ℚ) := [
  (.mass 388,(7/365)),
  (.window 0 [409, 444, 444, 444, 444, 444, 444],(1/365)),
  (.slice 388 391 [⟨(899/504),(227/126),false,1,1,0⟩],(7/365)),
  (.slice 421 444 [⟨(185/126),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(6/365)),
  (.early 391 409,(7/365)),
  (.early 409 421,(6/365))]

theorem cover_168_194_195_268_269 : Covered ⟨168,194,195,268,269⟩ :=
  covers_of_list (D:=497) (target:=false) (xs:=data_cover_168_194_195_268_269)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_194_195_269_270 : List (Row×ℚ) := [
  (.mass 388,(1)),
  (.window 0 [0, 188, 188],(1/2)),
  (.window 0 [0, 408, 420, 420, 444],(1/2)),
  (.mono 188 194,(1)),
  (.slice 382 388 [⟨(227/126),(463/252),false,1,1,0⟩],(1)),
  (.slice 388 391 [⟨(899/504),(227/126),false,1,1,0⟩],(2)),
  (.slice 420 444 [⟨(185/126),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/2)),
  (.early 391 408,(2)),
  (.early 408 420,(3/2))]

theorem cover_168_194_195_269_270 : Covered ⟨168,194,195,269,270⟩ :=
  covers_of_list (D:=497) (target:=true) (xs:=data_cover_168_194_195_269_270)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_268_269 : List (Row×ℚ) := [
  (.window 0 [0, 0, 309],(3/7)),
  (.window 0 [0, 158, 421, 421],(1/7)),
  (.window 0 [181, 199, 199, 421],(2/7)),
  (.mono 158 181,(1/7)),
  (.mono 181 195,(3/7)),
  (.mono 309 353,(3/7)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(4/7)),
  (.mono 353 376,(2/7)),
  (.early 394 421,(4/7))]

theorem cover_168_195_196_268_269 : Covered ⟨168,195,196,268,269⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_268_269)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_269_270 : List (Row×ℚ) := [
  (.window 0 [0, 0, 309],(3/7)),
  (.window 0 [0, 160, 420, 420],(1/7)),
  (.window 0 [182, 199, 199, 420],(2/7)),
  (.mono 160 182,(1/7)),
  (.mono 182 195,(3/7)),
  (.mono 309 355,(3/7)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(4/7)),
  (.mono 355 377,(2/7)),
  (.early 394 420,(4/7))]

theorem cover_168_195_196_269_270 : Covered ⟨168,195,196,269,270⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_269_270)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_135_136 : List (Row×ℚ) := [
  (.window 0 [212, 221, 221, 221, 221, 221, 221],(1/42)),
  (.window 0 [0, 0, 156],(1/2)),
  (.window 0 [97, 98, 98, 209],(1/3)),
  (.slice 96 97 [⟨(745/252),(187/63),false,1,0,0⟩],(1)),
  (.slice 97 98 [⟨(62/21),(745/252),false,1,0,0⟩],(2/3)),
  (.mono 156 193,(1/2)),
  (.mono 193 194,(1/6)),
  (.slice 209 212 [⟨(100/63),(8/5),true,1,0,0⟩],(1/6)),
  (.slice 212 221 [⟨(373/252),(3/2),false,2,0,0⟩,⟨(3/2),(100/63),true,1,0,0⟩],(1/7)),
  (.early 194 209,(1/2))]

theorem cover_84_96_97_135_136 : Covered ⟨84,96,97,135,136⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_136_137 : List (Row×ℚ) := [
  (.mass 192,(2/9)),
  (.window 0 [0, 0, 156],(1/3)),
  (.window 0 [98, 98, 98, 208],(2/9)),
  (.window 0 [0, 86, 208, 208],(1/3)),
  (.mono 86 96,(1/3)),
  (.mono 156 182,(1/3)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(2/3)),
  (.slice 192 194 [⟨(38/21),(115/63),false,1,1,0⟩],(2/9)),
  (.early 194 208,(8/9))]

theorem cover_84_96_97_136_137 : Covered ⟨84,96,97,136,137⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
