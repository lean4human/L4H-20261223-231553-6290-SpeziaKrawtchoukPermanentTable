import Reflected21Data

open Reflected21

private theorem block348 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,false,false] = 1990915112843745173427391081570241681736095797986799272337234441390624792903680 :=
  by decide +kernel

private theorem block349 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,false,true] = -2005520677830821667006245638216474133965051156636914894181974429956906026008576 :=
  by decide +kernel

private theorem block350 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,true,false] = -1932824890675812757576190323213654748887906969928607609585968438502473821323264 :=
  by decide +kernel

private theorem block351 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,true,true] = 1947421496170619705932282390071843158438559815213258509443320858644357129961472 :=
  by decide +kernel

private theorem block352 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,false,false] = 1316899380342955882913951291445825677870122200589617009709340263162443265474560 :=
  by decide +kernel

private theorem block353 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,false,true] = -1331539513886771148454595802496415077251005325426769566416630910951641076203520 :=
  by decide +kernel

private theorem block354 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,true,false] = -1258696902957315455570066001307627113780217533373033729812150273331869694033920 :=
  by decide +kernel

private theorem block355 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,true,true] = 1273326952702433552666965721432115236738477569991232161910469439899229378052096 :=
  by decide +kernel

private theorem block356 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,false,false] = -1417812382366957830462132097438661697432182403507224348838773132368504921522176 :=
  by decide +kernel

private theorem block357 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,false,true] = 1432464888395148570637289691146597671958365921319994076974076097990799535374336 :=
  by decide +kernel

private theorem block358 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,true,false] = 1359422951686099318241391909061943638951192431160234980547330891650643091521536 :=
  by decide +kernel

private theorem block359 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,true,true] = -1374065273305874877051473737109760558429818253631996471209597863714144932331520 :=
  by decide +kernel

theorem Reflected21.blockSum0Part29 :
    (flags29.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -8858882551532301431515054026264053367906243410609123323056087443278135296 := by
  simp only [flags29, List.map_cons, List.map_nil,
    block348, block349, block350, block351, block352, block353, block354, block355, block356, block357, block358, block359]
  decide +kernel
