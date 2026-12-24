import Reflected17Data

open Reflected17

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false] = 97113069432830094473421740393294591882900275200 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true] = -96621507428419481170072765832597226834100224000 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false] = -99765843200989843295869114586226203392733085696 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true] = 99265949192722876940369636417729114167081697280 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false] = -90747159616533513543927385768742129128880209920 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true] = 90242563736047597776443427957840295311515320320 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false] = 93515756185733324096803490066757245672028635136 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true] = -93002935616257731154040726559030825854995267584 :=
  by decide +kernel

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false] = -78009884994123401049121654141375600591103852544 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true] = 78108500487982595988114047984770973775037464576 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false] = 79491306613835361387050969431290199906336112640 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true] = -79581072650054278103548510750855014764374917120 :=
  by decide +kernel

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false] = 75303800028546672769464770557672402113345355776 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true] = -75386921323905150759894678110989786925726957568 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false] = -76903959967807875572240812395151803939060449280 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true] = 76978335945355773896123567750417121765280972800 :=
  by decide +kernel

theorem Reflected17.blockSum1Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -3175036977320923997585196646837449129984 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63]
  decide +kernel
