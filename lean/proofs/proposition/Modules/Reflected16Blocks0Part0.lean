import Reflected16Data

open Reflected16

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false] = -833584610916638990030849789145600 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true] = 13234550568491781569826198189043200 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false] = 4367176479517671833479823804689920 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true] = 509609407934589862106539773217377792 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false] = -1120815040353475577287134904487023104 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true] = 2139129127067068227805601367709552128 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false] = 289248663667652854647427954381377024 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true] = -1840592155860236130893632556673233408 :=
  by decide +kernel

theorem Reflected16.blockSum0Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -6651855107307949207923193647362048 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7]
  decide +kernel
