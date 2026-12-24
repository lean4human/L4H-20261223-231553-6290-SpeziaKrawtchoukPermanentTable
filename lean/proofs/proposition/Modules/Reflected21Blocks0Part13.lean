import Reflected21Data

open Reflected21

private theorem block156 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,false,false] = 6740933070168516882001722047770204509098992135134820801820740272030599872512 :=
  by decide +kernel

private theorem block157 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,false,true] = -6390722855849509860212269412276822111908740792790992117617035304154446168064 :=
  by decide +kernel

private theorem block158 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,true,false] = -7065000572680445091406365397896084714912796097266149560365829340254768726016 :=
  by decide +kernel

private theorem block159 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,true,true] = 6713511113260377186900638050142062152246832615401172852755236486195340902400 :=
  by decide +kernel

private theorem block160 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,false,false] = 17607624265022572001154178702930657724316507139765093577673531853181810638848 :=
  by decide +kernel

private theorem block161 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,false,true] = -17246780592357169267684071355103365997843214743787725951156426448703208816640 :=
  by decide +kernel

private theorem block162 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,true,false] = -17900524305098183070470742077284977036588445131836035688665824284250017366016 :=
  by decide +kernel

private theorem block163 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,true,true] = 17538311282340443822062924017736971536505723418281538978717960245690438254592 :=
  by decide +kernel

private theorem block164 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,false,false] = -16299690215573102099779752791251131163982773179205919977742256461579833835520 :=
  by decide +kernel

private theorem block165 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,false,true] = 15938831919996744742645998216941877951701041817159482173431926059357463117824 :=
  by decide +kernel

private theorem block166 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,true,false] = 16590263451648477043580977827673832705208962000591489101474662656636098707456 :=
  by decide +kernel

private theorem block167 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,true,true] = -16228037213598662894012774605841784122760267316427197112281336754792111800320 :=
  by decide +kernel

theorem Reflected21.blockSum0Part13 :
    (flags13.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -1280652719940605219536776458558568918178134980422921954651020642635218944 := by
  simp only [flags13, List.map_cons, List.map_nil,
    block156, block157, block158, block159, block160, block161, block162, block163, block164, block165, block166, block167]
  decide +kernel
