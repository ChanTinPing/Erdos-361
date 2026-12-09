import JSP000299.Certificates.CentralEnhancedList

namespace JSP000299.Certificates.CentralEnhanced

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def dataA133M149 : List (Row×ℚ) := [
  (.growth 441 402 291 326 1,(99/2095)),
  (.growth 458 402 308 326 1,(101/838)),
  (.growth 442 402 142 193 2,(15/838)),
  (.reflection 442 459 453 459 8 0,(973/4190)),
  (.basic (.window 1 0 [84, 269, 269, 269]),(183/2095)),
  (.basic (.window 0 1 [0, 30, 253]),(381/4190)),
  (.reflection 16 30 260 271 0 3,(3/838)),
  (.reflection 179 193 317 326 5 0,(15/838)),
  (.reflection 312 326 318 326 6 0,(43/838)),
  (.basic (.window 1 0 [0, 149, 150]),(777/4190)),
  (.basic (.window 0 1 [0, 149, 156]),(101/838)),
  (.reflection 0 30 212 239 3 0,(183/2095)),
  (.basic (.window 0 1 [0, 0, 301]),(101/838)),
  (.translation 142 151 0 2,(234/2095)),
  (.reflection 2 7 133 136 0 2,(3/838)),
  (.reflection 442 458 454 459 8 0,(101/838)),
  (.basic (.window 1 0 [130, 239, 239, 283]),(183/4190)),
  (.reflection 179 189 455 459 6 0,(54/2095)),
  (.basic (.window 0 1 [0, 141, 142]),(63/2095)),
  (.basic (.window 1 0 [133, 133, 133]),(71/4190)),
  (.basic (.window 1 0 [136, 189, 283, 283]),(153/2095)),
  (.translation 84 120 1 1,(183/2095)),
  (.reflection 179 188 322 326 5 0,(99/2095)),
  (.basic (.window 1 0 [288, 291, 291, 291, 322]),(54/2095)),
  (.basic (.window 0 1 [0, 0, 305]),(101/838)),
  (.unitSpan 0 2,(3/838)),
  (.unitSpan 7 16,(3/838)),
  (.monoSpan 120 130,(183/2095)),
  (.monoSpan 212 217,(183/2095)),
  (.monoSpan 368 372,(183/2095)),
  (.monoSpan 130 133,(549/4190)),
  (.monoSpan 136 141,(291/4190)),
  (.monoSpan 141 142,(417/4190)),
  (.unitSpan 149 150,(175/419)),
  (.unitSpan 150 151,(973/4190)),
  (.unitSpan 450 453,(973/4190)),
  (.unitSpan 151 156,(101/838)),
  (.unitSpan 298 301,(101/838)),
  (.unitSpan 308 312,(101/838)),
  (.unitSpan 188 189,(99/2095)),
  (.monoSpan 253 260,(381/4190)),
  (.monoSpan 260 263,(198/2095)),
  (.monoSpan 263 266,(213/4190)),
  (.monoSpan 269 271,(396/2095)),
  (.monoSpan 271 282,(777/4190)),
  (.monoSpan 283 288,(9/2095)),
  (.monoSpan 288 290,(63/2095)),
  (.unitSpan 312 317,(29/419)),
  (.unitSpan 317 318,(43/838)),
  (.unitSpan 449 450,(234/2095)),
  (.plateauSpan 402 416,(496/2095)),
  (.plateauSpan 416 421,(1787/4190)),
  (.plateauSpan 421 424,(379/838)),
  (.plateauSpan 424 441,(2219/4190)),
  (.plateauSpan 441 442,(2021/4190))]

theorem checkedA133M149 : Covered ⟨144,133,149⟩ :=
  covers_of_list (D:=459) (target:=true) (xs:=dataA133M149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.CentralEnhanced
