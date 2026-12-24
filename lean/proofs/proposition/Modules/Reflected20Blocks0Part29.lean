import Reflected20Data

open Reflected20

private theorem block464 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,false,false] = 2299635488053682639732755847757522997938479415223050391012076892979200 :=
  by decide +kernel

private theorem block465 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,false,true] = -2235436042044867143481234725829957613085342532894036338689281871577088 :=
  by decide +kernel

private theorem block466 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,true,false] = -2583491436382382207610866914966500647039441635002406318653043747323904 :=
  by decide +kernel

private theorem block467 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,true,true] = 2519430109449279679537055851656835197708417360845782022110217943121920 :=
  by decide +kernel

private theorem block468 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,false,false] = -1903533959556704903820100974875045260902741743555786240052883412221952 :=
  by decide +kernel

private theorem block469 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,false,true] = 1839251147078204660002239281432457614687611629225643951744577590788096 :=
  by decide +kernel

private theorem block470 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,true,false] = 2186223018042567543952618128581035666910784129430506560308650851696640 :=
  by decide +kernel

private theorem block471 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,true,true] = -2122078952890434262028237194592867882097869692879092296452106228858880 :=
  by decide +kernel

private theorem block472 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,false,false] = -2741173816284717891566483197203019937862408864045549949696191391334400 :=
  by decide +kernel

private theorem block473 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,false,true] = 2677165727254214457493497081744882213890013703782294854907858933252096 :=
  by decide +kernel

private theorem block474 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,true,false] = 3026163802965585465641947981709957437185234978138183116151371983749120 :=
  by decide +kernel

private theorem block475 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,true,true] = -2962294090151518581953272209797073745468547924786456928717613521960960 :=
  by decide +kernel

private theorem block476 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,false,false] = 2342278263494039752012193738273026215196934290748079396776190375100416 :=
  by decide +kernel

private theorem block477 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,false,true] = -2278182588869785143796671027747721777916677951357597381618447713042432 :=
  by decide +kernel

private theorem block478 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,true,false] = -2626107813100924173972400097282319978267577117876123022835472631070720 :=
  by decide +kernel

private theorem block479 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,true,true] = 2562151142706290274320269299117676466177626756000740417561869628211200 :=
  by decide +kernel

theorem Reflected20.blockSum0Part29 :
    (flags29.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -237469835536689132021113032945505199002767766142226318491648 := by
  simp only [flags29, List.map_cons, List.map_nil,
    block464, block465, block466, block467, block468, block469, block470, block471, block472, block473, block474, block475, block476, block477, block478, block479]
  decide +kernel
