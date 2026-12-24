import Reflected21Data

open Reflected21

private theorem block468 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,true,false,false] = 963313081429219601306018738524466232639740080556527206402149597611489839022080 :=
  by decide +kernel

private theorem block469 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,true,false,true] = -967650408259140819541895733730403175266655869736304958597645099259499225546752 :=
  by decide +kernel

private theorem block470 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,true,true,false] = -932639512675062669595004237313852451410365216705728233700107029351491939860480 :=
  by decide +kernel

private theorem block471 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,true,true,true] = 936984930392999026927289477905976005942294874296085460159834883192881514807296 :=
  by decide +kernel

private theorem block472 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,false,false,false] = 862741991670466900760129248911714618808357774881557553021447602225108521844736 :=
  by decide +kernel

private theorem block473 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,false,false,true] = -867134238460008393299766968287820410115925103031466376347034558046511562752000 :=
  by decide +kernel

private theorem block474 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,false,true,false] = -832047735920668390270052350192086043269127508585636771698080018337423763177472 :=
  by decide +kernel

private theorem block475 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,false,true,true] = 836448031793936700511647739614320002727422768177870652308406353728266418782208 :=
  by decide +kernel

private theorem block476 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,true,false,false] = -912680779915399910643445082568318975574867566251550308014648377502702598356992 :=
  by decide +kernel

private theorem block477 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,true,false,true] = 917085911002106970365221570469384217774744368374202218349215404604723738705920 :=
  by decide +kernel

private theorem block478 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,true,true,false] = 881854614793427577516502625522851132530947783939750203873959149814363350630400 :=
  by decide +kernel

private theorem block479 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,true,true,true] = -886267697492579858016174650547230061061319009338294876055377057668026817576960 :=
  by decide +kernel

theorem Reflected21.blockSum1Part39 :
    (flags39.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      8188359296736020470378309001093725247376577011769702120851011177476521984 := by
  simp only [flags39, List.map_cons, List.map_nil,
    block468, block469, block470, block471, block472, block473, block474, block475, block476, block477, block478, block479]
  decide +kernel
