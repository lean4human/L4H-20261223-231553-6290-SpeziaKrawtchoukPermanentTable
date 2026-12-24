import Reflected21Data

open Reflected21

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,true,false,false] = 28778528565624435478290264603405220820478168888398688819766886400 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,true,false,true] = -7829819513019085512599629674331987075761001825047147425266925568 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,true,true,false] = -52647662940923015247168999886006369175599097231228349332412432384 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,true,true,true] = 37760864158654053013956436496133244038513351637783079857176969216 :=
  by decide +kernel

private theorem block16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,false,false,false] = -1433063190718300581175457624860604270841935139628594587802684882944 :=
  by decide +kernel

private theorem block17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,false,false,true] = 1625578379124027109465933278458864381006302892020602934520960778240 :=
  by decide +kernel

private theorem block18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,false,true,false] = 818996960590273046778733516979387009707990950331169602670061158400 :=
  by decide +kernel

private theorem block19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,false,true,true] = -1076718593387085492404384111636006540661983355040354464092808806400 :=
  by decide +kernel

private theorem block20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,true,false,false] = 1398257802397986755060001933409442569990058822537925820062772494336 :=
  by decide +kernel

private theorem block21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,true,false,true] = -1553527511717626978237726126857116271105666723648176736782354743296 :=
  by decide +kernel

private theorem block22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,true,true,false] = -809354038902175277839703212809700041248736272489153589666216148992 :=
  by decide +kernel

private theorem block23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,true,true,true] = 972508475884109439083308365104041587054885761106932889817354076160 :=
  by decide +kernel

theorem Reflected21.blockSum1Part1 :
    (flags1.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -51259806458455591536815910672491467491451643339741859353651576832 := by
  simp only [flags1, List.map_cons, List.map_nil,
    block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23]
  decide +kernel
