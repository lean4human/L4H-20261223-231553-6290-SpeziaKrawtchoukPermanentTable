import Reflected21Data

open Reflected21

private theorem block360 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,false,false,false] = -1282592124284349836099188699799652541127318879153897637335271239418084455350272 :=
  by decide +kernel

private theorem block361 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,false,false,true] = 1298110281918948767746578896051284032008578734763649663811431520475699161858048 :=
  by decide +kernel

private theorem block362 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,false,true,false] = 1222157857017197120993863434759535214040926884625962096815861847309549710606336 :=
  by decide +kernel

private theorem block363 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,false,true,true] = -1237663763735885794502965133551705019405252801540373364779349887275854945320960 :=
  by decide +kernel

private theorem block364 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,true,false,false] = 1385567464781626105653257053170045129221073151576947260636285713628941711835136 :=
  by decide +kernel

private theorem block365 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,true,false,true] = -1401101973659646704679766760130334787721315336797156618595544700118403739811840 :=
  by decide +kernel

private theorem block366 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,true,true,false] = -1324940564323318790593200836295850404215673792983305157450570328256877476970496 :=
  by decide +kernel

private theorem block367 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,true,true,true] = 1340462715808113093078860738194908718527915546577244969760837413594145069465600 :=
  by decide +kernel

private theorem block368 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,false,false,false] = -1819391625486592652799944156728700523793374245175430569605848261659827726450688 :=
  by decide +kernel

private theorem block369 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,false,false,true] = 1833774809596746886574318277802367814328835420624756035589657521942293129461760 :=
  by decide +kernel

private theorem block370 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,false,true,false] = 1760481836021241785038467495614662460888226016781371950041075743347033960873984 :=
  by decide +kernel

private theorem block371 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,false,true,true] = -1774855117511676775829980552175036916579030939614563845649225051169374265671680 :=
  by decide +kernel

theorem Reflected21.blockSum1Part30 :
    (flags30.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      9796142403204580299756911523176173589759685204783239340292399240134524928 := by
  simp only [flags30, List.map_cons, List.map_nil,
    block360, block361, block362, block363, block364, block365, block366, block367, block368, block369, block370, block371]
  decide +kernel
