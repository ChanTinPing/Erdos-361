import JSP000299.Certificates.CentralEnhancedList

namespace JSP000299.Certificates.CentralEnhanced

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def dataA133M150 : List (Row×ℚ) := [
  (.growth 422 402 271 326 1,(9/44)),
  (.growth 439 402 288 326 1,(13/88)),
  (.reflection 442 459 453 459 8 0,(13/88)),
  (.basic (.window 1 0 [84, 269, 269, 269]),(29/220)),
  (.basic (.window 1 0 [0, 149, 150]),(61/220)),
  (.basic (.window 0 1 [20, 134, 134]),(2/55)),
  (.translation 39 60 2 0,(13/88)),
  (.reflection 17 89 19 89 2 0,(29/440)),
  (.reflection 179 196 314 326 5 0,(2/55)),
  (.basic (.window 0 1 [0, 0, 282]),(59/220)),
  (.reflection 0 9 133 140 0 2,(37/220)),
  (.reflection 133 161 132 157 0 3,(1/55)),
  (.reflection 287 305 441 453 0 6,(13/88)),
  (.reflection 40 66 42 66 2 0,(13/176)),
  (.basic (.window 1 0 [136, 194, 278, 283]),(37/220)),
  (.basic (.window 0 1 [0, 163, 163]),(1/55)),
  (.unitSpan 9 17,(37/220)),
  (.unitSpan 17 19,(9/88)),
  (.unitSpan 19 20,(2/55)),
  (.unitSpan 161 163,(2/55)),
  (.unitSpan 170 179,(2/55)),
  (.unitSpan 313 314,(2/55)),
  (.unitSpan 39 40,(13/88)),
  (.unitSpan 305 307,(13/88)),
  (.unitSpan 441 442,(13/88)),
  (.unitSpan 40 42,(13/176)),
  (.monoSpan 60 66,(13/88)),
  (.monoSpan 287 288,(13/88)),
  (.monoSpan 84 89,(29/220)),
  (.monoSpan 196 217,(29/220)),
  (.monoSpan 132 133,(1/55)),
  (.unitSpan 133 134,(4/55)),
  (.monoSpan 136 140,(37/220)),
  (.monoSpan 194 196,(37/220)),
  (.monoSpan 326 327,(37/220)),
  (.monoSpan 149 150,(61/220)),
  (.unitSpan 157 161,(1/55)),
  (.monoSpan 269 271,(5/22)),
  (.monoSpan 271 278,(1/44)),
  (.monoSpan 278 282,(21/110)),
  (.monoSpan 282 283,(2/11)),
  (.monoSpan 283 284,(4/55)),
  (.plateauSpan 402 411,(19/440)),
  (.plateauSpan 411 416,(93/440)),
  (.plateauSpan 416 422,(167/440)),
  (.plateauSpan 422 432,(7/40)),
  (.plateauSpan 432 439,(39/88)),
  (.plateauSpan 439 441,(13/44))]

theorem checkedA133M150 : Covered ⟨144,133,150⟩ :=
  covers_of_list (D:=459) (target:=true) (xs:=dataA133M150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.CentralEnhanced
