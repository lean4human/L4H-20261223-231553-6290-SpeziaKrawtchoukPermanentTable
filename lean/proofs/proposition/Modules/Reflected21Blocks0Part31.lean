import Reflected21Data

open Reflected21

private theorem block372 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,false,false] = 1803110245095081449914506008828783974347423022379686976896618276224802121318400 :=
  by decide +kernel

private theorem block373 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,false,true] = -1816729260793285696844807729429536835204000877010988247148919336995843599237120 :=
  by decide +kernel

private theorem block374 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,true,false] = -1746099902149552900860768087046766394486598516858284631133875533831838189486080 :=
  by decide +kernel

private theorem block375 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,true,true] = 1759710959750886177417492946427752106490831601103526402937953254954776701960192 :=
  by decide +kernel

private theorem block376 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,false,false] = 1574420388555664443997428132424296800852414785916707761652786321039965233872896 :=
  by decide +kernel

private theorem block377 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,false,true] = -1588133461700452175350360793666191466841109181965584174145413632615276127191040 :=
  by decide +kernel

private theorem block378 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,true,false] = -1517467059164048853461766955738226486045493452146229771780492285967718951157760 :=
  by decide +kernel

private theorem block379 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,true,true] = 1531172162779428265667373822894242985444374333694266769658870738393911678468096 :=
  by decide +kernel

private theorem block380 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,false,false] = -1671427838263471470361530094342341819445891379895063647570721564065893837701120 :=
  by decide +kernel

private theorem block381 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,false,true] = 1685150873303803716846544732256036326177746028136027922642013297470379288166400 :=
  by decide +kernel

private theorem block382 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,true,false] = 1614289562646066620476633886412759749705265349585983421001595579318405420810240 :=
  by decide +kernel

private theorem block383 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,true,true] = -1628004527057787522097236462970722942010876503844940903861075493751469427916800 :=
  by decide +kernel

theorem Reflected21.blockSum0Part31 :
    (flags31.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -7856997667944656490593949914001015914790904892120850660379825799688093696 := by
  simp only [flags31, List.map_cons, List.map_nil,
    block372, block373, block374, block375, block376, block377, block378, block379, block380, block381, block382, block383]
  decide +kernel
