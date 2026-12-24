import Reflected20Data

open Reflected20

private theorem block144 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,false,false] = -2540575823957543363924526600797345328856680565206298203491244441600 :=
  by decide +kernel

private theorem block145 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,false,true] = 3021210293175984515617161016123477966994369456610163611805396500480 :=
  by decide +kernel

private theorem block146 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,true,false] = 317087928357880556505079244493541203201740659462772236933499191296 :=
  by decide +kernel

private theorem block147 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,true,true] = -800102373858942529768607258174510334579421031706288003226804420608 :=
  by decide +kernel

private theorem block148 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,false,false] = 2023319175666321095770999641082074055640912068918326994526388879360 :=
  by decide +kernel

private theorem block149 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,false,true] = -2517547366572437215634892509869292118636623231956730378320972087296 :=
  by decide +kernel

private theorem block150 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,true,false] = 200953335544768986931523738378385250964822861627752152960577044480 :=
  by decide +kernel

private theorem block151 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,true,true] = 295655759738236326581383369418076328351549761607310945069618429952 :=
  by decide +kernel

private theorem block152 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,false,false] = -4846571895272145003351211956513756161197934176094646928935934230528 :=
  by decide +kernel

private theorem block153 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,false,true] = 4335960090452298956106671618182858557766452183326621571870747525120 :=
  by decide +kernel

private theorem block154 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,true,false] = 7099975767083905419483808854684557128604160596169186793753883443200 :=
  by decide +kernel

private theorem block155 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,true,true] = -6587013048431157729920053671806993368656039255066940460958555832320 :=
  by decide +kernel

private theorem block156 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,false,false] = 5322460171830310737398622782879184499767571534534310697239492689920 :=
  by decide +kernel

private theorem block157 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,false,true] = -4798266892585162491206239000861707112699059161066712821731304669184 :=
  by decide +kernel

private theorem block158 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,true,false] = -7576496422068201529744444023847669150553367410372961184062740889600 :=
  by decide +kernel

private theorem block159 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true,true,true] = 7049951470975783346508886971786939835411362310409562328556906741760 :=
  by decide +kernel

theorem Reflected20.blockSum0Part9 :
    (flags9.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      170079900077354162215157821251523816601195429351988953874432 := by
  simp only [flags9, List.map_cons, List.map_nil,
    block144, block145, block146, block147, block148, block149, block150, block151, block152, block153, block154, block155, block156, block157, block158, block159]
  decide +kernel
