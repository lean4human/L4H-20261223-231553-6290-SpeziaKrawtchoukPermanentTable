import Reflected21Data

open Reflected21

private theorem block408 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,false,false,false] = -192255495472485885021692656481569340030707887396430102470844969398997616689152 :=
  by decide +kernel

private theorem block409 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,false,false,true] = 195716483533804644259628812936976706336937831738697490190080883732488608808960 :=
  by decide +kernel

private theorem block410 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,false,true,false] = 163797132274772224091355020477058331633356019429712716292662119679282642944000 :=
  by decide +kernel

private theorem block411 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,false,true,true] = -167237210317259215633106133638444186560210957489620118033833632595125716647936 :=
  by decide +kernel

private theorem block412 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,true,false,false] = 234624620177875558784829350416191342564096659376429671717265406776564875526144 :=
  by decide +kernel

private theorem block413 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,true,false,true] = -238151044819407600014036928340303331245510893752721597077720644305178368933888 :=
  by decide +kernel

private theorem block414 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,true,true,false] = -206039689135389070639751637394889592059661765043373517980745072860266324033536 :=
  by decide +kernel

private theorem block415 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,true,true,true] = 209545116715273167613747810103751844374092658478307930061569855383102386339840 :=
  by decide +kernel

private theorem block416 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,false,false,false] = 112518092402135317925938057980155029036790159441817038591467451344799328632832 :=
  by decide +kernel

private theorem block417 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,false,false,true] = -115197992810262111354757752144911556783900916113850060077975978892346995507200 :=
  by decide +kernel

private theorem block418 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,false,true,false] = -84504552858051866224710331126446925583404941106892328251814343062545649106944 :=
  by decide +kernel

private theorem block419 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,false,true,true] = 87162145821033522718144565024624798171570957473586081907098261680747676958720 :=
  by decide +kernel

theorem Reflected21.blockSum1Part34 :
    (flags34.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -22394487961313494411822187806880146553074964336795132790662517475151708160 := by
  simp only [flags34, List.map_cons, List.map_nil,
    block408, block409, block410, block411, block412, block413, block414, block415, block416, block417, block418, block419]
  decide +kernel
