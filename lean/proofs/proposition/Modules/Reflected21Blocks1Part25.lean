import Reflected21Data

open Reflected21

private theorem block300 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,true,false,false] = -128512017195265652786619697054516956723602980304566231519436779977293841825792 :=
  by decide +kernel

private theorem block301 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,true,false,true] = 146254836447625137630021506795365924338471501342231132945453462443862408560640 :=
  by decide +kernel

private theorem block302 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,true,true,false] = 67943512062211916816158277757553430258903076592066096378162728906085996953600 :=
  by decide +kernel

private theorem block303 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,true,true,true] = -85640936391978275278046525479059542501923633518451611485719019065749025062912 :=
  by decide +kernel

private theorem block304 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,false,false,false] = 600274783063870736435478603002846260106981688044140265337476376346050428928000 :=
  by decide +kernel

private theorem block305 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,false,false,true] = -617241647990970484396714443521846426623664552080651303230513186609457161830400 :=
  by decide +kernel

private theorem block306 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,false,true,false] = -540311033814392346868221532231684656338922185045194445345399039958542450688000 :=
  by decide +kernel

private theorem block307 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,false,true,true] = 557235261167379425699397272584652399021205862413084065824089749101047183310848 :=
  by decide +kernel

private theorem block308 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,true,false,false] = -703503328089519134819319307170007444509799776505207225446444708413956562092032 :=
  by decide +kernel

private theorem block309 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,true,false,true] = 720531847126756866403270300005631867426236734227801360889654581319533728890880 :=
  by decide +kernel

private theorem block310 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,true,true,false] = 643348052051428099659455357113500359356256424012081066955979346812069857984512 :=
  by decide +kernel

private theorem block311 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,true,true,true] = -660333840085205978612992826158199312373457982787773940140769708782707393167360 :=
  by decide +kernel

theorem Reflected21.blockSum1Part25 :
    (flags25.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      45488351940309881866985644235901436684176389559231162533802120943169961984 := by
  simp only [flags25, List.map_cons, List.map_nil,
    block300, block301, block302, block303, block304, block305, block306, block307, block308, block309, block310, block311]
  decide +kernel
