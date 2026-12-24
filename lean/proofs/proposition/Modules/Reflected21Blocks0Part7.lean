import Reflected21Data

open Reflected21

private theorem block84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,false,false] = 664008462418408406231332682274798343774817186527205305941130074679934976 :=
  by decide +kernel

private theorem block85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,false,true] = -677467477069168520722258876410295740212719645727131557859701138286182400 :=
  by decide +kernel

private theorem block86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,true,false] = -548646417239791838572019192681579525315398417339361873565312407184605184 :=
  by decide +kernel

private theorem block87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,true,true] = 560740815871360408718177037683969239788043627032885036772322534196510720 :=
  by decide +kernel

private theorem block88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,false,false] = 51966403337908486587601255322083111203858964960043397028529282230517760 :=
  by decide +kernel

private theorem block89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,false,true] = -62071701653766417513531877375792022085753249915185198489908031464144896 :=
  by decide +kernel

private theorem block90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,true,false] = 60232533567133388443250468811928379984001812340611777639396396928860160 :=
  by decide +kernel

private theorem block91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,true,true] = -51477718999972820213412070170573308693700129281410742373220987101511680 :=
  by decide +kernel

private theorem block92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,false,false] = -384746041630175119679857859885012290058551887710784882745529800788541440 :=
  by decide +kernel

private theorem block93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,false,true] = 394386102120471232083940037003071728521324647460341369235549181488136192 :=
  by decide +kernel

private theorem block94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,true,false] = 267426922815911419572137295912964828927709854641469133437388207431876608 :=
  by decide +kernel

private theorem block95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,true,true] = -275735776788386678763366138287864808064280621715839475402857239373938688 :=
  by decide +kernel

theorem Reflected21.blockSum0Part7 :
    (flags7.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -1383893250068053828007237802302062230647858727157710382213927243087872 := by
  simp only [flags7, List.map_cons, List.map_nil,
    block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95]
  decide +kernel
