import Reflected17Data

open Reflected17

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false] = 87073883375517984620899064490801816894072422400 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true] = -86682286035041643835050186273514305145012224000 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false] = -89624107802549833051069138825187557226657611776 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true] = 89225124900685261798062435338073438124580536320 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false] = -80831072639783112467552788648126802383293382656 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true] = 80425685593886953619688051518289348216741691392 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false] = 83500503978417568375893234383946374411678908416 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true] = -83087832740144739240263288031609844040416100352 :=
  by decide +kernel

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false] = -68119489208943916718225200128196920503271686144 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true] = 68306933160860318558370824760020484532123729920 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false] = 69483472189717446597495302332992146149883248640 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true] = -69663014849789543184822145037411887187566264320 :=
  by decide +kernel

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false] = 65507986036876831445473073959911198318099693568 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true] = -65679205411135758894572620731493903248956325888 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false] = -66994247469798999655410490518416263827884605440 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true] = 67157663705719658747876478423074060240525721600 :=
  by decide +kernel

theorem Reflected17.blockSum0Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -3215505523283207392986848616675352248320 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63]
  decide +kernel
