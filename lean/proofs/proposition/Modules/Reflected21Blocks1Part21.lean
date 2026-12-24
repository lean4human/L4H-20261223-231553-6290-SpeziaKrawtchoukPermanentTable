import Reflected21Data

open Reflected21

private theorem block252 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,true,false,false] = 5823501155270713049329403766179657661451713324402477830995354945203990429696 :=
  by decide +kernel

private theorem block253 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,true,false,true] = -5657642574431183324935449437473199081492914004275454364585072071510587342848 :=
  by decide +kernel

private theorem block254 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,true,true,false] = -5761730030862737938333122977669289231958141823541820324388212213942413426688 :=
  by decide +kernel

private theorem block255 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,true,true,true] = 5595269743685537298428749867440603238050744183787527337569381646153128345600 :=
  by decide +kernel

private theorem block256 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,false,false,false] = 497418880185437708530444937321861417828820572149999578443389526323538750865408 :=
  by decide +kernel

private theorem block257 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,false,false,true] = -516891178265041069489293404597266887896425628494263346222737042818653243834368 :=
  by decide +kernel

private theorem block258 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,false,true,false] = -435973138482454294237192661144137547142790488361281910661228227910918637355008 :=
  by decide +kernel

private theorem block259 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,false,true,true] = 455399879162465340139452963713272348415414464716559534598156407416305001431040 :=
  by decide +kernel

private theorem block260 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,true,false,false] = -608909158671744391800693632479094637689017589935008778370131407350234500562944 :=
  by decide +kernel

private theorem block261 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,true,false,true] = 628441918580213939446373711880762636290893907071951505190000580564037696225280 :=
  by decide +kernel

private theorem block262 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,true,true,false] = 547260110076064289838443075439467159400932275247384168709859427353628334096384 :=
  by decide +kernel

private theorem block263 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,true,true,true] = -566747215409212630343195567447642502372965681684409952674036669094598163824640 :=
  by decide +kernel

theorem Reflected21.blockSum1Part21 :
    (flags21.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -504530608778831170996094300240579086767608696470507135953210990644953088 := by
  simp only [flags21, List.map_cons, List.map_nil,
    block252, block253, block254, block255, block256, block257, block258, block259, block260, block261, block262, block263]
  decide +kernel
