import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_168_203_204_273_274 : List (Row×ℚ) := [
  (.window 1 [0, 0, 232],(1/56)),
  (.window 0 [205, 434, 434, 434, 434, 434],(1/56)),
  (.window 0 [203, 426, 434, 434, 434, 434],(5/56)),
  (.window 0 [0, 1, 472, 476],(1/56)),
  (.window 1 [232, 232, 232, 232],(23/224)),
  (.window 0 [0, 0, 273],(1/28)),
  (.window 0 [7, 29, 205],(3/14)),
  (.window 0 [2, 29, 210],(3/14)),
  (.unit 0 1,(7/8)),
  (.unit 1 2,(6/7)),
  (.unit 2 7,(9/14)),
  (.unit 7 29,(3/7)),
  (.unit 204 205,(1/56)),
  (.unit 406 408,(5/56)),
  (.mono 472 476,(1/56)),
  (.early 408 413,(9/28)),
  (.early 413 426,(15/28)),
  (.early 426 434,(25/56))]

theorem cover_0_168_203_204_273_274 : Covered false ⟨168,203,204,273,274⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_273_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_137_138 : List (Row×ℚ) := [
  (.window 0 [0, 0, 234, 244],(7/204)),
  (.window 0 [99, 100, 100, 196],(2/17)),
  (.window 0 [0, 9, 235, 235],(7/204)),
  (.window 0 [0, 0, 139],(19/204)),
  (.window 0 [98, 98, 98, 184],(2/17)),
  (.window 1 [0, 0, 103],(13/204)),
  (.window 0 [0, 1, 240, 240],(13/408)),
  (.window 0 [0, 184, 216, 216, 216],(2/17)),
  (.window 0 [2, 2, 137],(7/68)),
  (.window 0 [2, 2, 237, 237],(19/408)),
  (.window 1 [2, 3, 107],(7/204)),
  (.unit 0 1,(59/136)),
  (.unit 1 2,(41/102)),
  (.unit 2 3,(7/102)),
  (.unit 3 9,(7/204)),
  (.unit 98 99,(35/408)),
  (.unit 100 103,(13/204)),
  (.unit 137 139,(5/204)),
  (.mono 139 140,(7/204)),
  (.mono 234 235,(7/204)),
  (.mono 184 196,(4/17)),
  (.unit 197 198,(2/17)),
  (.early 198 216,(6/17))]

theorem cover_0_84_98_99_137_138 : Covered false ⟨84,98,99,137,138⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_137_138) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_99_100_137_138 : List (Row×ℚ) := [
  (.window 0 [2, 3, 236, 236],(1/18)),
  (.window 0 [80, 99, 99, 199],(29/756)),
  (.window 0 [100, 100, 100, 177],(29/756)),
  (.window 0 [101, 101, 197, 216, 216],(20/189)),
  (.window 0 [99, 102, 198, 216, 216],(1/54)),
  (.window 0 [99, 101, 199, 216, 216],(11/378)),
  (.window 0 [0, 0, 136],(1/9)),
  (.window 0 [0, 0, 139],(1/9)),
  (.window 0 [97, 97, 97, 186],(1/54)),
  (.window 0 [2, 2, 235, 238],(1/9)),
  (.window 0 [101, 102, 196, 216, 216],(1/27)),
  (.window 1 [0, 0, 99],(1/9)),
  (.unit 0 2,(1/3)),
  (.unit 2 3,(1/18)),
  (.mono 80 97,(29/756)),
  (.mono 177 179,(29/756)),
  (.mono 97 99,(71/756)),
  (.unit 99 100,(29/252)),
  (.mono 136 137,(1/9)),
  (.unit 137 139,(1/9)),
  (.mono 186 196,(1/54)),
  (.mono 197 198,(20/189)),
  (.unit 199 200,(1/21)),
  (.early 200 201,(41/126)),
  (.early 201 216,(8/21))]

theorem cover_0_84_99_100_137_138 : Covered false ⟨84,99,100,137,138⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_137_138) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_138_140 : List (Row×ℚ) := [
  (.transport 1 96 97,(9/64)),
  (.window 0 [3, 3, 235, 237],(9/64)),
  (.window 0 [0, 190, 214, 214, 214],(3/32)),
  (.window 1 [0, 0, 101],(3/32)),
  (.window 0 [99, 99, 99, 181],(3/32)),
  (.window 0 [0, 86, 196, 196],(1/16)),
  (.window 0 [93, 97, 98, 190],(1/8)),
  (.window 0 [0, 0, 138],(3/16)),
  (.unit 0 3,(9/32)),
  (.unit 197 198,(9/32)),
  (.mono 86 93,(1/16)),
  (.mono 93 96,(3/16)),
  (.mono 99 101,(3/16)),
  (.mono 96 97,(3/64)),
  (.mono 97 98,(5/16)),
  (.unit 98 99,(3/32)),
  (.mono 181 184,(3/32)),
  (.mono 237 239,(3/32)),
  (.mono 184 190,(1/32)),
  (.mono 190 191,(1/4)),
  (.mono 191 195,(1/8)),
  (.unit 236 237,(3/64)),
  (.early 198 214,(9/32))]

theorem cover_0_84_98_99_138_140 : Covered false ⟨84,98,99,138,140⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_138_140) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_99_100_138_140 : List (Row×ℚ) := [
  (.window 1 [0, 0, 99],(3/32)),
  (.window 0 [0, 0, 138],(3/16)),
  (.window 0 [101, 101, 101, 174],(11/160)),
  (.window 0 [90, 99, 214, 214, 214],(1/80)),
  (.window 0 [0, 189, 214, 214, 214],(13/160)),
  (.window 0 [1, 2, 237, 237],(9/64)),
  (.window 0 [91, 98, 99, 189],(11/80)),
  (.window 0 [0, 100, 198, 198],(3/40)),
  (.unit 0 1,(9/32)),
  (.unit 1 2,(9/64)),
  (.mono 90 91,(1/80)),
  (.mono 91 98,(3/20)),
  (.mono 98 99,(23/80)),
  (.unit 100 101,(21/320)),
  (.mono 174 189,(11/160)),
  (.mono 189 190,(11/40)),
  (.mono 190 197,(11/80)),
  (.unit 199 200,(3/40)),
  (.early 200 214,(9/32))]

theorem cover_0_84_99_100_138_140 : Covered false ⟨84,99,100,138,140⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_138_140) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_274_276 : List (Row×ℚ) := [
  (.transport 1 195 196,(2/21)),
  (.transport 1 196 197,(2/21)),
  (.transport 1 197 198,(2/21)),
  (.window 0 [191, 201, 202, 358],(2/21)),
  (.window 0 [0, 0, 278],(1/6)),
  (.window 0 [0, 0, 474, 478],(1/42)),
  (.window 0 [199, 202, 395, 432, 432],(4/21)),
  (.window 0 [0, 0, 273],(1/18)),
  (.window 0 [2, 2, 470, 478],(1/7)),
  (.window 1 [0, 0, 199],(1/9)),
  (.unit 0 2,(2/7)),
  (.mono 191 195,(2/21)),
  (.mono 198 199,(2/21)),
  (.mono 358 391,(2/21)),
  (.mono 199 200,(25/63)),
  (.unit 200 201,(2/21)),
  (.unit 401 402,(2/21)),
  (.mono 273 274,(1/18)),
  (.unit 274 278,(1/6)),
  (.mono 395 399,(4/21)),
  (.mono 470 473,(1/21)),
  (.unit 473 474,(1/42)),
  (.early 402 432,(8/21))]

theorem cover_0_168_200_201_274_276 : Covered false ⟨168,200,201,274,276⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_274_276 : List (Row×ℚ) := [
  (.transport 1 200 201,(1/10)),
  (.window 0 [10, 30, 203],(1/20)),
  (.window 0 [0, 0, 275],(1/5)),
  (.window 0 [0, 0, 475, 476],(1/10)),
  (.window 1 [0, 0, 231],(1/10)),
  (.window 0 [1, 31, 211],(1/20)),
  (.window 0 [197, 202, 202, 393],(2/35)),
  (.window 0 [200, 202, 393, 432, 432],(3/14)),
  (.unit 0 1,(1/5)),
  (.unit 274 275,(1/5)),
  (.unit 1 10,(3/20)),
  (.unit 10 30,(1/10)),
  (.unit 505 507,(1/10)),
  (.unit 30 31,(1/20)),
  (.unit 202 203,(1/20)),
  (.mono 197 200,(2/35)),
  (.mono 200 201,(6/35)),
  (.unit 201 202,(23/70)),
  (.unit 403 404,(23/70)),
  (.mono 231 232,(1/20)),
  (.mono 393 398,(19/70)),
  (.mono 398 401,(3/14)),
  (.early 404 412,(53/140)),
  (.early 412 432,(3/7))]

theorem cover_0_168_201_202_274_276 : Covered false ⟨168,201,202,274,276⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_274_276 : List (Row×ℚ) := [
  (.window 0 [8, 30, 204],(3/28)),
  (.window 1 [0, 0, 232],(1/14)),
  (.window 0 [202, 204, 402, 432, 432],(3/14)),
  (.window 0 [2, 30, 210],(3/28)),
  (.window 1 [232, 232, 232, 232],(1/28)),
  (.window 0 [0, 0, 272],(1/7)),
  (.window 0 [1, 2, 474, 474],(1/14)),
  (.unit 0 1,(4/7)),
  (.unit 1 2,(1/2)),
  (.unit 2 8,(9/28)),
  (.unit 8 30,(3/14)),
  (.unit 202 203,(1/14)),
  (.unit 203 204,(1/7)),
  (.mono 272 274,(1/7)),
  (.mono 402 404,(3/14)),
  (.early 406 412,(9/28)),
  (.early 412 432,(3/7))]

theorem cover_0_168_202_203_274_276 : Covered false ⟨168,202,203,274,276⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_274_276 : List (Row×ℚ) := [
  (.window 0 [8, 28, 205],(3/14)),
  (.window 0 [205, 432, 432, 432, 432, 432],(3/28)),
  (.window 1 [0, 0, 231],(1/56)),
  (.window 1 [231, 231, 231, 231],(23/224)),
  (.window 0 [0, 0, 271],(1/28)),
  (.window 0 [0, 1, 474, 474],(1/56)),
  (.window 0 [2, 28, 211],(3/14)),
  (.unit 0 1,(7/8)),
  (.unit 1 2,(6/7)),
  (.unit 2 8,(9/14)),
  (.unit 8 28,(3/7)),
  (.unit 203 204,(5/56)),
  (.unit 204 205,(3/28)),
  (.mono 271 274,(1/28)),
  (.early 408 414,(9/28)),
  (.early 414 432,(15/28))]

theorem cover_0_168_203_204_274_276 : Covered false ⟨168,203,204,274,276⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_276_278 : List (Row×ℚ) := [
  (.window 0 [10, 32, 202],(1/20)),
  (.window 0 [200, 200, 200, 352],(2/35)),
  (.window 1 [0, 0, 229],(1/20)),
  (.window 0 [0, 0, 279],(1/5)),
  (.window 0 [4, 29, 211],(1/20)),
  (.window 0 [0, 0, 473, 479],(1/10)),
  (.window 0 [199, 201, 400, 430, 430],(19/140)),
  (.window 1 [0, 0, 232],(1/20)),
  (.window 0 [201, 202, 399, 430, 430],(11/140)),
  (.unit 0 4,(1/5)),
  (.unit 276 279,(1/5)),
  (.unit 4 10,(3/20)),
  (.unit 10 29,(1/10)),
  (.unit 29 32,(1/20)),
  (.unit 210 211,(1/20)),
  (.unit 505 508,(1/20)),
  (.mono 199 200,(19/140)),
  (.unit 200 201,(41/140)),
  (.unit 201 202,(11/140)),
  (.mono 202 204,(1/20)),
  (.mono 352 399,(2/35)),
  (.unit 400 401,(1/28)),
  (.unit 401 402,(1/4)),
  (.mono 473 479,(1/10)),
  (.early 402 411,(53/140)),
  (.early 411 430,(3/7))]

theorem cover_0_168_200_201_276_278 : Covered false ⟨168,200,201,276,278⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
