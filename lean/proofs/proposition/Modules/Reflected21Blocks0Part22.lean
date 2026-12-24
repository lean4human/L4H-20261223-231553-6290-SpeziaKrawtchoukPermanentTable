import Reflected21Data

open Reflected21

private theorem block264 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,false,false] = -250045752327410063862580808011522715284902125451070950298097906111023299952640 :=
  by decide +kernel

private theorem block265 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,false,true] = 268724099176502860355396223360945947443927511910514622738275016113183594119168 :=
  by decide +kernel

private theorem block266 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,true,false] = 190583038058979291601367292035719186708764250418092765458604109773191291863040 :=
  by decide +kernel

private theorem block267 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,true,true] = -209218606340850949029586833022110437212825665856468443311435955798841120260096 :=
  by decide +kernel

private theorem block268 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,false,false] = 359166864509858518925347833800681317575433508950062268438174764511476244807680 :=
  by decide +kernel

private theorem block269 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,false,true] = -377902532115617789553912317961201710489852908530924043244758281498643094568960 :=
  by decide +kernel

private theorem block270 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,true,false] = -299502487235662464598733861647396840114057529978408331633154466396573521674240 :=
  by decide +kernel

private theorem block271 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,true,true] = 318195284976219209780142072004374115253029048428987170961295605628317644881920 :=
  by decide +kernel

private theorem block272 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,false,false] = -848208819523646023904175841775318179479820086614457259034768676619306829611008 :=
  by decide +kernel

private theorem block273 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,false,true] = 866089318313175063989549568479296492501121621235979857339340249360002736717824 :=
  by decide +kernel

private theorem block274 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,true,false] = 789142478109960036107537248766910522606373724234020454640064499711015764623360 :=
  by decide +kernel

private theorem block275 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,true,true] = -806982846624435067342255908692931517651480181469288351990772833450680024825856 :=
  by decide +kernel

theorem Reflected21.blockSum0Part22 :
    (flags22.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      40038977072622468094667337446181855711167277039760062766125222119386120192 := by
  simp only [flags22, List.map_cons, List.map_nil,
    block264, block265, block266, block267, block268, block269, block270, block271, block272, block273, block274, block275]
  decide +kernel
