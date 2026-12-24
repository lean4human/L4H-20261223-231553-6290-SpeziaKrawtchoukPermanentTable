import Reflected20Data

open Reflected20

private theorem block400 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,false,false] = -5807013896315898132439983352224591565982749203658447169011802689241088 :=
  by decide +kernel

private theorem block401 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,false,true] = 5769204900135103211232476532462422835878689628507901937321271063740416 :=
  by decide +kernel

private theorem block402 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,true,false] = 5965388047294043736154719429506782981143917444991172962051441989517312 :=
  by decide +kernel

private theorem block403 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,true,true] = -5927907495058132144538909490005561085321749863228330857714604427968512 :=
  by decide +kernel

private theorem block404 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,false,false] = 5481259571546840452002207566255340173582691397707966692539303930626048 :=
  by decide +kernel

private theorem block405 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,false,true] = -5443625546560719208675879681234303571856762994208199870472783870820352 :=
  by decide +kernel

private theorem block406 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,true,false] = -5638634639172558972737707782477987989717693594676144559342057936650240 :=
  by decide +kernel

private theorem block407 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,true,true] = 5601329596706319135092437219140239101489265271809356803942473659318272 :=
  by decide +kernel

private theorem block408 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,false,false] = 6239336609974409512661469234390772961511424813934086565346746963066880 :=
  by decide +kernel

private theorem block409 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,false,true] = -6201215742664455351109097430695850181031892581063130425055548478062592 :=
  by decide +kernel

private theorem block410 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,true,false] = -6399991609582678352026140011589807886868887069595857399528334227931136 :=
  by decide +kernel

private theorem block411 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,true,true] = 6362199489558056473024435621106122266009470373329135118409940235976704 :=
  by decide +kernel

private theorem block412 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,false,false] = -5907209293060757506012885106629408152958644858122490030663837545398272 :=
  by decide +kernel

private theorem block413 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,false,true] = 5869259140249945938396240037308889173851418552131326493040572954050560 :=
  by decide +kernel

private theorem block414 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,true,false] = 6066871177072419809339649768265298624053019299316249956618171588804608 :=
  by decide +kernel

private theorem block415 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,true,true] = -6029250309858156289698273877071461780611267501861488951900704014860288 :=
  by decide +kernel

theorem Reflected20.blockSum0Part25 :
    (flags25.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      263782310664758676506895903170249115313107265580249194168320 := by
  simp only [flags25, List.map_cons, List.map_nil,
    block400, block401, block402, block403, block404, block405, block406, block407, block408, block409, block410, block411, block412, block413, block414, block415]
  decide +kernel
