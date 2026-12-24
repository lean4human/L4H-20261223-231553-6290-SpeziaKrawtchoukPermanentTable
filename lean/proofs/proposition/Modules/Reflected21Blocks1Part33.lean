import Reflected21Data

open Reflected21

private theorem block396 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,true,false,false] = 6659849127655031794622069068294991767957462112527113897983672259798248718336 :=
  by decide +kernel

private theorem block397 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,true,false,true] = -2966685485678633214974330279218432839591997686535849276160370434186516889600 :=
  by decide +kernel

private theorem block398 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,true,true,false] = -35138171450634590081386388316039302069410702928208195188746100048929216266240 :=
  by decide +kernel

private theorem block399 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,true,true,true] = 31467871566558800280647099681878302186443669770746436131747690433846462906368 :=
  by decide +kernel

private theorem block400 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,false,false,false] = 219559275180187273975406462197168299869822957755608282561247808663887949070336 :=
  by decide +kernel

private theorem block401 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,false,false,true] = -223044632972057367176229324847647217249869852440271633998840337410836200947712 :=
  by decide +kernel

private theorem block402 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,false,true,false] = -191339752850426151870858004322859174423200332228979300949137490395776344391680 :=
  by decide +kernel

private theorem block403 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,false,true,true] = 194804367903201092680952504935710976259809903550866516545693610565198212497408 :=
  by decide +kernel

private theorem block404 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,true,false,false] = -262104444796612790785896578061395606735285166236758807399849569958925231456256 :=
  by decide +kernel

private theorem block405 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,true,false,true] = 265654761921599513746569706591756299050508440505283917160018422379748303831040 :=
  by decide +kernel

private theorem block406 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,true,true,false] = 233758572849919748085584917134165311276585030970824004979312457629134156201984 :=
  by decide +kernel

private theorem block407 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,true,true,true] = -237288060169060678407661414903223626888038352177447266162523669683298841395200 :=
  by decide +kernel

theorem Reflected21.blockSum1Part33 :
    (flags33.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      22950824651249026776718878590820205731060967655218300746123999660981878784 := by
  simp only [flags33, List.map_cons, List.map_nil,
    block396, block397, block398, block399, block400, block401, block402, block403, block404, block405, block406, block407]
  decide +kernel
