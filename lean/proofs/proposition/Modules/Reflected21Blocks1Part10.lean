import Reflected21Data

open Reflected21

private theorem block120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,false,false,false] = -76320283978845636001895947669747125004691531293632590700944595659784192 :=
  by decide +kernel

private theorem block121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,false,false,true] = 61723914981664998370527829123592337966193799980322531323059945728901120 :=
  by decide +kernel

private theorem block122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,false,true,false] = 12356312850496164984981899979420212127767098053459114846082626037481472 :=
  by decide +kernel

private theorem block123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,false,true,true] = 3058743015529971856922603401071080657409548397805246508127043285155840 :=
  by decide +kernel

private theorem block124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,true,false,false] = 200992298103228989402830015265066480924662329056917309669521516511887360 :=
  by decide +kernel

private theorem block125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,true,false,true] = -185651336213590083719628271478001940751994028882231156395741145133481984 :=
  by decide +kernel

private theorem block126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,true,true,false] = -133326386315168195915295168108178361079110837011697624351984144435118080 :=
  by decide +kernel

private theorem block127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,true,true,true] = 117184027736414740718308791221662918384006220670485399021553722547240960 :=
  by decide +kernel

private theorem block128 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,false,false,false] = -7589261096452964812133413905451709690507208931353835818069959670841548472320 :=
  by decide +kernel

private theorem block129 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,false,false,true] = 7232214436911375935918092557644363657068245586689954528120767402695301529600 :=
  by decide +kernel

private theorem block130 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,false,true,false] = 7980149869085782220865739006924997170146849423337262639408332983852047794176 :=
  by decide +kernel

private theorem block131 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,false,true,true] = -7621738426361064277932934134453471179485142792131268717994811213349325373440 :=
  by decide +kernel

theorem Reflected21.blockSum1Part10 :
    (flags10.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      1364800473308797667180276415914842825967529141084059694249177325357760512 := by
  simp only [flags10, List.map_cons, List.map_nil,
    block120, block121, block122, block123, block124, block125, block126, block127, block128, block129, block130, block131]
  decide +kernel
