import Reflected21Data

open Reflected21

private theorem block492 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,false,false] = -619223182187432365864545002974478560135524228895545586674631017734573156990976 :=
  by decide +kernel

private theorem block493 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,false,true] = 623255552983541862262554117133539924441317785215117437398808927740595300990976 :=
  by decide +kernel

private theorem block494 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,true,false] = 588903452183074057090692790706073031440984788056738383652700899873510297436160 :=
  by decide +kernel

private theorem block495 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,true,true] = -592944606179652455671774464547747226243622126773955259213681201183375793061888 :=
  by decide +kernel

private theorem block496 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,false,false] = 835991118219382983652918791055876525278621431961771139030046199727465923870720 :=
  by decide +kernel

private theorem block497 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,false,true] = -839406403195445051012923588457843895787051864771929546840445655949591101571072 :=
  by decide +kernel

private theorem block498 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,true,false] = -806985287871526706790901984133257504029094729919783658944923283163583409553408 :=
  by decide +kernel

private theorem block499 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,true,true] = 810411297941751647500350726623498055423835582585330150140352071986454095462400 :=
  by decide +kernel

private theorem block500 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,false,false] = -883654077487219389792206829106971327657813283418694536676278447447252599308288 :=
  by decide +kernel

private theorem block501 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,false,true] = 887080668273031619530391579574539038964372923026244982510570916682766594605056 :=
  by decide +kernel

private theorem block502 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,true,false] = 854526859800423253483674477150278430061683056438623495158967332033162349903872 :=
  by decide +kernel

private theorem block503 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,true,true] = -857964085960404034651086369741821918540203783262221788215345784776055324672000 :=
  by decide +kernel

theorem Reflected21.blockSum0Part41 :
    (flags41.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -8693480474580262855756718315426782494449758304788673859042210476822888448 := by
  simp only [flags41, List.map_cons, List.map_nil,
    block492, block493, block494, block495, block496, block497, block498, block499, block500, block501, block502, block503]
  decide +kernel
