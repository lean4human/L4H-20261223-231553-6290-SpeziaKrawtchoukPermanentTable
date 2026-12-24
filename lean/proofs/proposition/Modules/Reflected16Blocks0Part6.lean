import Reflected16Data

open Reflected16

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false] = 47338615832686517127312495330978175290880 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true] = -46917973348543516229356208548251266413056 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false] = -46795199232513102132097041156838093976064 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true] = 46372326164116824868018886497347940290048 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false] = -48358061628559221986292953560735102759424 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true] = 47921017260694773829521316947720963853824 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false] = 47836580944276437896651948883436322409984 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true] = -47397320499465878964129738667022821691904 :=
  by decide +kernel

theorem Reflected16.blockSum0Part6 :
    (flags6.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -14507307165590371294273363882995712 := by
  simp only [flags6, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55]
  decide +kernel
