import Reflected16Data

open Reflected16

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false] = -6883137815391122675679723524421390848 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true] = 11184582153382199116172429220298870272 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false] = 8507936050450534683176318331417497088 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true] = -12897280586400396440761734338441605632 :=
  by decide +kernel

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false] = 15533220768041029887383850374391303680 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true] = -20580772356531046108223310805333406208 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false] = -17998453807883395545282787105533817344 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true] = 23141409390328226621317091065851710976 :=
  by decide +kernel

theorem Reflected16.blockSum0Part1 :
    (flags1.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      7503795996029538102133218229161984 := by
  simp only [flags1, List.map_cons, List.map_nil,
    block8, block9, block10, block11, block12, block13, block14, block15]
  decide +kernel
