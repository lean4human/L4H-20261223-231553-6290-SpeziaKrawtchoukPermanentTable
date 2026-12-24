import Reflected20Data

open Reflected20

private theorem block352 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,false,false] = -11103452476941321383621319343132919545534426502465488853585973013905408 :=
  by decide +kernel

private theorem block353 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,false,true] = 10992687418381717584785461554433928616729853540072933278584906899783680 :=
  by decide +kernel

private theorem block354 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,true,false] = 11480294189701157439447131751091237459863314953971794894668430403698688 :=
  by decide +kernel

private theorem block355 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false,true,true] = -11369637159087727286982259522421568250124097091255107750299576775475200 :=
  by decide +kernel

private theorem block356 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,false,false] = 10424609322698103858641152415522407697493498596231035456943918206156800 :=
  by decide +kernel

private theorem block357 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,false,true] = -10313740889570432676224165272458703660671395085806939413562126782955520 :=
  by decide +kernel

private theorem block358 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,true,false] = -10800367016079393022925864087052895730055793535060187209235546331152384 :=
  by decide +kernel

private theorem block359 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true,true,true] = 10689607289043670367601236344827634956591867816632260332758228325629952 :=
  by decide +kernel

private theorem block360 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,false,false] = 11902944986041939592194051209305183667424862549119536701165726173495296 :=
  by decide +kernel

private theorem block361 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,false,true] = -11792724908421721909294101107167317994404975392713492628933099516854272 :=
  by decide +kernel

private theorem block362 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,true,false] = -12280193194229168715189283035237482979630957418787166215331065786007552 :=
  by decide +kernel

private theorem block363 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,true,true] = 12170081571647843732802273025750872211489362536978993502212864763494400 :=
  by decide +kernel

private theorem block364 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,false,false] = -11221559305593903952934915941226532799765213650789409580903567877734400 :=
  by decide +kernel

private theorem block365 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,false,true] = 11111231648519307660348690711482204197996999211290992992564441901957120 :=
  by decide +kernel

private theorem block366 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,true,false] = 11597729178828472633140096011301206440527102561496962567403965020897280 :=
  by decide +kernel

private theorem block367 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,true,true] = -11487510654682273452851688914267458150928525203558471939549266979061760 :=
  by decide +kernel

theorem Reflected20.blockSum0Part22 :
    (flags22.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      256270468936495800749796137001477885358246134902258631966720 := by
  simp only [flags22, List.map_cons, List.map_nil,
    block352, block353, block354, block355, block356, block357, block358, block359, block360, block361, block362, block363, block364, block365, block366, block367]
  decide +kernel
