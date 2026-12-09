import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_168_194_195_276_277 : List (Row×ℚ) := [
  (.window 0 [0, 0, 310],(1/2)),
  (.window 0 [317, 413, 413, 413, 413, 413],(1/36)),
  (.window 0 [194, 197, 197, 413],(1/3)),
  (.slice 194 197 [⟨(1481/504),(745/252),false,1,0,0⟩],(2/3)),
  (.mono 310 317,(1/2)),
  (.mono 317 388,(19/36)),
  (.mono 388 391,(7/36)),
  (.early 391 413,(17/36))]

theorem cover_168_194_195_276_277 : Covered ⟨168,194,195,276,277⟩ :=
  covers_of_list (D:=497) (target:=true) (xs:=data_cover_168_194_195_276_277)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_194_195_277_278 : List (Row×ℚ) := [
  (.window 0 [0, 0, 310],(1/2)),
  (.window 0 [322, 412, 412, 412, 412, 412],(1/36)),
  (.window 0 [195, 197, 197, 412],(1/3)),
  (.slice 194 195 [⟨(1487/504),(745/252),false,1,0,0⟩],(1)),
  (.slice 195 197 [⟨(1481/504),(1487/504),false,1,0,0⟩],(2/3)),
  (.mono 310 322,(1/2)),
  (.mono 322 389,(19/36)),
  (.mono 389 391,(7/36)),
  (.early 391 412,(17/36))]

theorem cover_168_194_195_277_278 : Covered ⟨168,194,195,277,278⟩ :=
  covers_of_list (D:=497) (target:=true) (xs:=data_cover_168_194_195_277_278)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_276_277 : List (Row×ℚ) := [
  (.window 0 [0, 0, 309],(1/8)),
  (.window 1 [6, 8, 219],(1/8)),
  (.window 0 [189, 199, 199, 413],(1/8)),
  (.window 0 [0, 9, 300],(1/8)),
  (.window 0 [0, 189, 413, 413],(1/4)),
  (.slice 0 6 [],(3/8)),
  (.slice 384 394 [⟨(445/252),(115/63),false,1,1,0⟩],(3/8)),
  (.slice 6 8 [],(1/4)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(1/4)),
  (.slice 284 300 [],(1/4)),
  (.slice 495 496 [],(1/4)),
  (.slice 8 9 [],(1/8)),
  (.slice 204 219 [],(1/8)),
  (.slice 282 284 [],(1/8)),
  (.slice 300 309 [],(1/8)),
  (.mono 189 195,(3/8)),
  (.early 394 413,(5/8))]

theorem cover_168_195_196_276_277 : Covered ⟨168,195,196,276,277⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_276_277)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_195_196_277_278 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/5)),
  (.window 0 [0, 0, 309],(1/9)),
  (.window 1 [3, 8, 218],(2/45)),
  (.window 1 [0, 26, 201],(1/45)),
  (.window 0 [9, 23, 277],(1/45)),
  (.window 0 [0, 199, 412, 412],(2/5)),
  (.slice 0 3 [],(7/45)),
  (.slice 3 8 [],(1/9)),
  (.slice 303 309 [],(1/9)),
  (.slice 8 9 [],(1/15)),
  (.slice 9 23 [],(2/45)),
  (.slice 280 285 [],(2/45)),
  (.slice 478 495 [],(2/45)),
  (.slice 23 26 [],(1/45)),
  (.slice 199 201 [⟨(983/336),(1475/504),false,1,0,0⟩],(1/45)),
  (.slice 204 218 [],(1/45)),
  (.slice 472 478 [⟨(143/112),(82/63),false,1,0,1⟩],(1/45)),
  (.mono 188 195,(2/5)),
  (.slice 195 199 [⟨(1475/504),(1487/504),false,1,0,0⟩],(19/45)),
  (.slice 285 303 [],(4/45)),
  (.slice 495 496 [],(4/45)),
  (.slice 383 394 [⟨(445/252),(923/504),false,1,1,0⟩],(2/5)),
  (.early 394 412,(4/5))]

theorem cover_168_195_196_277_278 : Covered ⟨168,195,196,277,278⟩ :=
  covers_of_list (D:=496) (target:=true) (xs:=data_cover_168_195_196_277_278)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_139_140 : List (Row×ℚ) := [
  (.window 0 [98, 99, 99, 205],(1/8)),
  (.window 0 [0, 4, 151],(1/8)),
  (.window 0 [0, 3, 152],(1/8)),
  (.window 0 [0, 94, 202, 205],(1/4)),
  (.window 1 [0, 4, 109],(1/8)),
  (.slice 0 3 [],(3/8)),
  (.slice 195 196 [⟨(299/168),(451/252),false,1,1,0⟩],(3/8)),
  (.slice 3 4 [],(1/4)),
  (.slice 97 98 [⟨(53/18),(745/252),false,1,0,0⟩],(1/4)),
  (.slice 143 151 [],(1/4)),
  (.slice 191 195 [⟨(451/252),(11/6),false,1,1,0⟩],(1/4)),
  (.slice 248 249 [],(1/4)),
  (.mono 94 97,(1/4)),
  (.slice 98 99 [⟨(493/168),(53/18),false,1,0,0⟩],(1/8)),
  (.slice 101 109 [],(1/8)),
  (.slice 139 143 [],(1/8)),
  (.slice 151 152 [],(1/8)),
  (.mono 99 100,(1/8)),
  (.early 196 202,(5/8)),
  (.early 202 205,(3/8))]

theorem cover_84_97_98_139_140 : Covered ⟨84,97,98,139,140⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_197_198_273_274 : List (Row×ℚ) := [
  (.window 1 [3, 11, 220],(3/20)),
  (.window 0 [0, 23, 284],(21/80)),
  (.window 0 [185, 195, 202, 416],(7/80)),
  (.window 0 [0, 200, 382, 416],(7/40)),
  (.window 1 [220, 220, 220, 262],(3/80)),
  (.slice 0 3 [],(9/16)),
  (.slice 3 11 [],(33/80)),
  (.slice 11 23 [],(21/80)),
  (.slice 197 200 [⟨(184/63),(1481/504),false,1,0,0⟩],(21/80)),
  (.slice 481 493 [],(21/80)),
  (.mono 185 195,(7/80)),
  (.mono 382 392,(7/80)),
  (.mono 195 197,(7/40)),
  (.slice 200 202 [⟨(733/252),(184/63),false,1,0,0⟩],(7/80)),
  (.mono 262 276,(3/80)),
  (.slice 276 284 [],(9/80)),
  (.slice 397 399 [⟨(125/72),(881/504),false,1,1,0⟩],(7/40)),
  (.slice 493 494 [],(21/40)),
  (.early 399 416,(21/80))]

theorem cover_168_197_198_273_274 : Covered ⟨168,197,198,273,274⟩ :=
  covers_of_list (D:=494) (target:=true) (xs:=data_cover_168_197_198_273_274)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_199_200_268_269 : List (Row×ℚ) := [
  (.window 1 [224, 224, 224, 255],(1/32)),
  (.window 1 [0, 0, 236],(13/32)),
  (.window 0 [0, 13, 292],(3/32)),
  (.window 0 [192, 268, 268, 268],(3/32)),
  (.slice 0 13 [],(3/32)),
  (.slice 212 224 [],(3/32)),
  (.slice 268 292 [],(3/32)),
  (.slice 391 404 [⟨(215/126),(899/504),false,1,1,0⟩],(3/32)),
  (.slice 421 467 [⟨(671/504),(235/168),false,1,0,1⟩,⟨(971/672),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(3/32)),
  (.mono 192 199,(3/32)),
  (.mono 236 255,(13/32)),
  (.mono 255 268,(7/16)),
  (.slice 467 491 [⟨(145/112),(671/504),false,1,0,1⟩],(3/8)),
  (.slice 491 492 [],(15/32)),
  (.early 404 421,(3/32))]

theorem cover_168_199_200_268_269 : Covered ⟨168,199,200,268,269⟩ :=
  covers_of_list (D:=492) (target:=true) (xs:=data_cover_168_199_200_268_269)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_199_200_269_270 : List (Row×ℚ) := [
  (.window 1 [223, 223, 223, 257],(1/32)),
  (.window 1 [0, 0, 235],(13/32)),
  (.window 0 [0, 13, 292],(3/32)),
  (.window 0 [189, 269, 269, 269],(3/32)),
  (.slice 0 13 [],(3/32)),
  (.slice 212 223 [],(3/32)),
  (.slice 269 292 [],(3/32)),
  (.slice 388 404 [⟨(215/126),(227/126),false,1,1,0⟩],(3/32)),
  (.slice 420 468 [⟨(167/126),(39/28),false,1,0,1⟩,⟨(971/672),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(3/32)),
  (.mono 189 199,(3/32)),
  (.mono 235 257,(13/32)),
  (.mono 257 269,(7/16)),
  (.slice 468 491 [⟨(433/336),(167/126),false,1,0,1⟩],(3/8)),
  (.slice 491 492 [],(15/32)),
  (.early 404 420,(3/32))]

theorem cover_168_199_200_269_270 : Covered ⟨168,199,200,269,270⟩ :=
  covers_of_list (D:=492) (target:=true) (xs:=data_cover_168_199_200_269_270)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
