import JSP000299.Certificates.CentralEnhancedList

namespace JSP000299.Certificates.CentralEnhanced

set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def dataA133M148 : List (Row×ℚ) := [
  (.growth 443 402 294 326 1,(79/1167)),
  (.growth 458 402 309 326 1,(41/1167)),
  (.growth 443 402 145 193 2,(2/1167)),
  (.reflection 444 459 453 459 8 0,(368/1167)),
  (.basic (.window 1 0 [84, 269, 269, 269]),(67/1167)),
  (.reflection 443 454 265 270 1 5,(41/1167)),
  (.reflection 311 330 180 194 5 0,(2/1167)),
  (.reflection 311 332 446 459 7 0,(13/389)),
  (.basic (.window 1 0 [0, 148, 151]),(310/1167)),
  (.reflection 0 11 127 136 0 2,(27/389)),
  (.reflection 178 189 455 459 6 0,(41/1167)),
  (.basic (.window 0 1 [22, 133, 133]),(27/389)),
  (.translation 83 120 1 0,(67/1167)),
  (.basic (.window 1 0 [0, 5, 294]),(79/1167)),
  (.basic (.window 1 0 [132, 189, 285, 285]),(79/1167)),
  (.basic (.window 1 0 [254, 279, 285, 285, 380]),(35/389)),
  (.basic (.window 0 1 [0, 0, 284]),(103/389)),
  (.reflection 443 453 281 285 0 6,(368/1167)),
  (.reflection 145 151 240 242 3 1,(2/1167)),
  (.reflection 170 190 320 335 5 0,(38/1167)),
  (.reflection 443 458 320 328 7 0,(41/1167)),
  (.basic (.window 1 0 [136, 136, 136]),(160/3501)),
  (.unitSpan 0 5,(79/1167)),
  (.unitSpan 11 22,(27/389)),
  (.unitSpan 83 84,(67/1167)),
  (.unitSpan 253 254,(67/1167)),
  (.monoSpan 120 127,(67/1167)),
  (.monoSpan 127 132,(148/1167)),
  (.monoSpan 132 133,(227/1167)),
  (.monoSpan 136 138,(79/1167)),
  (.monoSpan 320 322,(79/1167)),
  (.monoSpan 328 330,(79/1167)),
  (.unitSpan 148 151,(308/1167)),
  (.unitSpan 170 178,(43/1167)),
  (.unitSpan 178 180,(2/1167)),
  (.monoSpan 189 190,(38/1167)),
  (.monoSpan 254 265,(38/1167)),
  (.monoSpan 332 335,(38/1167)),
  (.monoSpan 193 194,(2/1167)),
  (.monoSpan 240 242,(2/1167)),
  (.monoSpan 269 270,(41/1167)),
  (.monoSpan 279 281,(35/389)),
  (.monoSpan 380 387,(35/389)),
  (.monoSpan 281 284,(1/1167)),
  (.unitSpan 309 311,(41/1167)),
  (.unitSpan 454 455,(41/1167)),
  (.monoSpan 326 328,(40/389)),
  (.monoSpan 330 332,(77/1167)),
  (.unitSpan 443 444,(407/1167)),
  (.unitSpan 444 446,(13/389)),
  (.plateauSpan 402 412,(77/1167)),
  (.plateauSpan 412 418,(182/1167)),
  (.plateauSpan 418 427,(550/1167)),
  (.plateauSpan 427 432,(629/1167)),
  (.plateauSpan 432 443,(938/1167))]

theorem checkedA133M148 : Covered ⟨144,133,148⟩ :=
  covers_of_list (D:=459) (target:=true) (xs:=dataA133M148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.CentralEnhanced
