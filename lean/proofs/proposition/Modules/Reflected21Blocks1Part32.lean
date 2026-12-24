import Reflected21Data

open Reflected21

private theorem block384 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,false,false,false] = 23783520332594080700631595671638133980092647515993012900815233680044745293824 :=
  by decide +kernel

private theorem block385 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,false,false,true] = -20129254782456618907621294620886226498841650512892018365197327798776312627200 :=
  by decide +kernel

private theorem block386 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,false,true,false] = -51888648421067467394731290644494826709229938343805555100523624871891671449600 :=
  by decide +kernel

private theorem block387 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,false,true,true] = 48256993478468124774836543771675085860627155521396954731078032165685239480320 :=
  by decide +kernel

private theorem block388 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,true,false,false] = 19767536402334328744527444518955678073155068236359947501329118363123695222784 :=
  by decide +kernel

private theorem block389 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,true,false,true] = -23489414143034858746899296468579698897446759893420864609981424929107901153280 :=
  by decide +kernel

private theorem block390 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,true,true,false] = 8467020577546175843849442083031114808792231477659584956306039505963030937600 :=
  by decide +kernel

private theorem block391 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,true,true,true] = -4767840290848445845824709459786948666371141134229592503749327247952798810112 :=
  by decide +kernel

private theorem block392 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,false,false,false] = -50026095919011401218645239701351887364325787671045820867105838255875937009664 :=
  by decide +kernel

private theorem block393 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,false,false,true] = 46401018695452071376104862019991625011157541001572581788894765921771957780480 :=
  by decide +kernel

private theorem block394 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,false,true,false] = 78374776134583615791848602493747501977171501104035967319473607637011248709632 :=
  by decide +kernel

private theorem block395 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,false,true,true] = -74772475845959931453801595968496329798201047885100917751381750460624341565440 :=
  by decide +kernel

theorem Reflected21.blockSum1Part32 :
    (flags32.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -22863781400326335724936304556778223420180583476720000042496290629045190656 := by
  simp only [flags32, List.map_cons, List.map_nil,
    block384, block385, block386, block387, block388, block389, block390, block391, block392, block393, block394, block395]
  decide +kernel
