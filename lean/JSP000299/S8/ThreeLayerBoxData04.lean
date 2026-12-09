import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_84_99_100_141_142 : List (Row×ℚ) := [
  (.window 0 [0, 0, 141],(2/13)),
  (.window 0 [96, 96, 96, 189],(2/13)),
  (.window 0 [0, 0, 237, 240],(3/26)),
  (.window 0 [0, 99, 180, 198],(4/13)),
  (.window 1 [0, 0, 96],(1/13)),
  (.mono 96 99,(7/13)),
  (.mono 180 189,(4/13)),
  (.mono 189 195,(6/13)),
  (.mono 237 240,(1/26))]

theorem cover_0_84_99_100_141_142 : Covered false ⟨84,99,100,141,142⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_141_142) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_198_199_284_286 : List (Row×ℚ) := [
  (.window 0 [0, 396, 422, 422, 422],(8/179)),
  (.window 1 [0, 0, 225],(19/179)),
  (.window 0 [24, 24, 198],(19/358)),
  (.window 0 [0, 0, 264],(19/179)),
  (.window 0 [200, 200, 200, 384],(45/358)),
  (.window 0 [196, 200, 422, 422, 422],(45/358)),
  (.window 0 [0, 0, 287],(19/179)),
  (.window 0 [3, 3, 462, 486],(19/179)),
  (.unit 0 3,(57/179)),
  (.unit 3 24,(19/179)),
  (.unit 222 225,(19/179)),
  (.unit 284 287,(19/179)),
  (.unit 485 486,(19/179)),
  (.unit 509 510,(19/179)),
  (.mono 196 198,(45/358)),
  (.mono 384 394,(45/358)),
  (.unit 198 200,(52/179)),
  (.mono 200 201,(38/179)),
  (.mono 264 284,(19/179)),
  (.unit 396 398,(3/358)),
  (.early 398 422,(183/358))]

theorem cover_0_168_198_199_284_286 : Covered false ⟨168,198,199,284,286⟩ :=
  covers_of_list (D:=510) (xs:=data_cover_0_168_198_199_284_286) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_199_200_284_286 : List (Row×ℚ) := [
  (.window 1 [0, 0, 224],(1/9)),
  (.window 0 [23, 23, 199],(1/18)),
  (.window 0 [196, 199, 422, 422, 422],(1/14)),
  (.window 0 [201, 201, 201, 395],(1/14)),
  (.window 0 [0, 0, 281],(2/9)),
  (.window 0 [0, 0, 473, 480],(1/9)),
  (.window 0 [201, 201, 415, 422, 422],(8/63)),
  (.unit 0 23,(1/9)),
  (.unit 222 224,(1/9)),
  (.unit 508 509,(1/9)),
  (.mono 196 199,(1/14)),
  (.unit 199 201,(59/126)),
  (.mono 281 284,(2/9)),
  (.unit 398 400,(8/63)),
  (.mono 473 480,(1/9)),
  (.early 400 415,(25/42)),
  (.early 415 422,(59/126))]

theorem cover_0_168_199_200_284_286 : Covered false ⟨168,199,200,284,286⟩ :=
  covers_of_list (D:=509) (xs:=data_cover_0_168_199_200_284_286) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_280_282 : List (Row×ℚ) := [
  (.transport 1 192 193,(2/35)),
  (.window 0 [182, 200, 426, 426, 426],(1/20)),
  (.window 0 [5, 29, 210],(1/20)),
  (.window 0 [184, 201, 426, 426, 426],(1/140)),
  (.window 0 [204, 204, 400, 426, 426],(1/20)),
  (.window 1 [0, 0, 228],(1/10)),
  (.window 0 [11, 28, 205],(1/20)),
  (.window 0 [202, 202, 202, 346],(2/35)),
  (.window 0 [202, 202, 404, 426, 426],(3/28)),
  (.window 0 [0, 0, 275],(1/5)),
  (.window 0 [2, 4, 473, 473],(1/10)),
  (.unit 0 2,(2/5)),
  (.unit 2 4,(3/10)),
  (.unit 4 5,(1/5)),
  (.unit 5 11,(3/20)),
  (.unit 11 28,(1/10)),
  (.unit 28 29,(1/20)),
  (.mono 182 184,(1/20)),
  (.mono 210 211,(1/20)),
  (.mono 228 229,(1/20)),
  (.mono 184 192,(2/35)),
  (.mono 193 200,(2/35)),
  (.mono 346 382,(2/35)),
  (.unit 200 201,(41/140)),
  (.unit 201 202,(2/7)),
  (.mono 275 280,(1/5)),
  (.mono 474 475,(1/5)),
  (.mono 382 384,(1/140)),
  (.unit 401 402,(1/140)),
  (.mono 473 474,(1/7)),
  (.early 402 404,(11/28)),
  (.early 404 405,(27/70)),
  (.early 405 410,(61/140)),
  (.early 410 426,(17/35))]

theorem cover_0_168_200_201_280_282 : Covered false ⟨168,200,201,280,282⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_280_282) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_280_282 : List (Row×ℚ) := [
  (.window 1 [32, 280, 280, 280],(2/31)),
  (.window 0 [0, 0, 276],(3/31)),
  (.window 0 [0, 0, 474, 477],(3/62)),
  (.window 0 [10, 203, 312, 426],(1/31)),
  (.window 0 [202, 203, 402, 426, 426],(9/124)),
  (.window 0 [2, 211, 312, 426],(1/31)),
  (.window 1 [0, 0, 227],(9/62)),
  (.window 0 [201, 203, 403, 426, 426],(9/124)),
  (.window 0 [12, 27, 204],(9/124)),
  (.window 0 [4, 26, 213],(9/124)),
  (.unit 0 2,(13/31)),
  (.unit 2 4,(12/31)),
  (.unit 4 10,(39/124)),
  (.unit 10 12,(35/124)),
  (.unit 12 26,(13/62)),
  (.unit 26 27,(17/124)),
  (.unit 27 32,(2/31)),
  (.unit 201 202,(27/124)),
  (.unit 202 203,(9/62)),
  (.mono 204 205,(9/124)),
  (.mono 227 228,(9/124)),
  (.mono 276 280,(3/31)),
  (.mono 474 477,(3/62)),
  (.early 404 405,(11/62)),
  (.early 405 412,(1/4)),
  (.early 412 414,(35/124)),
  (.early 414 426,(11/31))]

theorem cover_0_168_201_202_280_282 : Covered false ⟨168,201,202,280,282⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_280_282) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_280_282 : List (Row×ℚ) := [
  (.window 0 [19, 21, 202],(2/19)),
  (.window 1 [32, 280, 280, 280],(5/38)),
  (.window 0 [0, 402, 404, 426, 426],(1/38)),
  (.window 0 [0, 0, 275],(1/38)),
  (.window 1 [0, 0, 226],(4/19)),
  (.window 0 [0, 0, 473, 477],(1/76)),
  (.window 0 [6, 206, 312, 426],(5/76)),
  (.window 0 [3, 208, 312, 427],(5/76)),
  (.unit 0 3,(9/19)),
  (.unit 3 6,(31/76)),
  (.unit 6 19,(13/38)),
  (.unit 19 21,(9/38)),
  (.unit 21 32,(5/38)),
  (.unit 205 206,(5/76)),
  (.unit 426 427,(5/76)),
  (.unit 221 223,(2/19)),
  (.unit 223 226,(4/19)),
  (.mono 275 280,(1/38)),
  (.mono 402 404,(1/38)),
  (.unit 404 406,(1/19)),
  (.mono 473 477,(1/76)),
  (.early 406 408,(1/19)),
  (.early 408 410,(9/76)),
  (.early 410 426,(7/38))]

theorem cover_0_168_202_203_280_282 : Covered false ⟨168,202,203,280,282⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_280_282) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_280_282 : List (Row×ℚ) := [
  (.window 0 [0, 36, 205],(18/317)),
  (.window 1 [203, 225, 225, 225],(11/317)),
  (.window 0 [0, 2, 239],(18/317)),
  (.window 0 [0, 0, 466, 483],(11/634)),
  (.window 0 [17, 21, 203],(60/317)),
  (.window 1 [0, 0, 225],(27/317)),
  (.window 1 [26, 282, 282, 282],(18/317)),
  (.window 1 [220, 220, 220, 220],(15/317)),
  (.window 0 [0, 201, 306, 442],(18/317)),
  (.window 0 [0, 399, 406, 426, 426],(24/317)),
  (.unit 0 2,(174/317)),
  (.unit 2 17,(156/317)),
  (.unit 17 21,(96/317)),
  (.unit 21 26,(36/317)),
  (.unit 26 36,(18/317)),
  (.mono 201 203,(18/317)),
  (.unit 224 225,(60/317)),
  (.unit 500 505,(60/317)),
  (.unit 280 282,(54/317)),
  (.mono 399 404,(24/317)),
  (.mono 404 406,(6/317)),
  (.unit 406 408,(30/317)),
  (.mono 466 483,(11/634)),
  (.early 408 426,(48/317))]

theorem cover_0_168_203_204_280_282 : Covered false ⟨168,203,204,280,282⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_280_282) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_282_284 : List (Row×ℚ) := [
  (.window 0 [0, 2, 282],(1/23)),
  (.window 0 [0, 0, 308],(2/23)),
  (.window 0 [202, 202, 408, 424, 424],(7/46)),
  (.window 0 [0, 0, 470, 482],(1/46)),
  (.window 1 [24, 282, 282, 282],(2/23)),
  (.window 1 [0, 0, 226],(7/46)),
  (.window 0 [12, 26, 206],(7/92)),
  (.window 0 [5, 27, 212],(7/92)),
  (.unit 0 2,(10/23)),
  (.unit 2 5,(9/23)),
  (.unit 5 12,(29/92)),
  (.unit 12 24,(11/46)),
  (.unit 24 26,(7/46)),
  (.unit 26 27,(7/92)),
  (.unit 205 206,(7/92)),
  (.unit 200 202,(6/23)),
  (.mono 226 227,(7/92)),
  (.unit 306 308,(2/23)),
  (.mono 470 482,(1/46)),
  (.early 402 406,(7/23)),
  (.early 412 424,(7/23)),
  (.early 406 408,(35/92)),
  (.early 408 412,(21/92))]

theorem cover_0_168_200_201_282_284 : Covered false ⟨168,200,201,282,284⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_282_284) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_282_284 : List (Row×ℚ) := [
  (.window 1 [0, 0, 223],(3/16)),
  (.window 0 [20, 22, 201],(3/28)),
  (.window 0 [186, 201, 424, 424, 424],(1/14)),
  (.window 1 [24, 282, 282, 282],(1/8)),
  (.window 0 [0, 0, 306],(1/8)),
  (.window 0 [0, 203, 361, 387],(1/28)),
  (.window 1 [223, 224, 225, 225],(3/448)),
  (.unit 0 20,(19/56)),
  (.unit 20 22,(13/56)),
  (.unit 22 24,(1/8)),
  (.mono 186 201,(1/14)),
  (.unit 201 203,(1/28)),
  (.unit 221 223,(3/28)),
  (.unit 223 224,(9/448)),
  (.unit 224 225,(3/224)),
  (.mono 361 387,(1/28)),
  (.unit 402 404,(5/28)),
  (.unit 505 506,(87/448)),
  (.unit 506 507,(45/224)),
  (.early 404 424,(3/14))]

theorem cover_0_168_201_202_282_284 : Covered false ⟨168,201,202,282,284⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_282_284) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_284_286 : List (Row×ℚ) := [
  (.window 1 [0, 0, 223],(1/12)),
  (.window 0 [21, 23, 200],(1/6)),
  (.window 1 [223, 223, 223, 223],(1/16)),
  (.window 0 [202, 202, 412, 422, 422],(1/6)),
  (.window 0 [0, 0, 274],(1/6)),
  (.window 0 [2, 2, 474, 474],(1/12)),
  (.unit 0 2,(1/2)),
  (.unit 2 21,(1/3)),
  (.unit 507 508,(1/3)),
  (.unit 21 23,(1/6)),
  (.unit 200 202,(1/6)),
  (.unit 221 223,(1/6)),
  (.unit 400 402,(1/6)),
  (.mono 274 284,(1/6)),
  (.early 402 412,(1/2)),
  (.early 412 422,(1/3))]

theorem cover_0_168_200_201_284_286 : Covered false ⟨168,200,201,284,286⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_284_286) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
