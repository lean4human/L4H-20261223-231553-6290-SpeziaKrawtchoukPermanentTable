import Reflected21Data

open Reflected21

private theorem block144 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,false,false] = 4817709161686400866685993603877870549637346226584739588137639619820781568000 :=
  by decide +kernel

private theorem block145 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,false,true] = -4474202862479482937067131135652284377096343261524331701775188756091803533312 :=
  by decide +kernel

private theorem block146 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,true,false] = -5156653457660604922627869369152248281375835292460625340579925871850076241920 :=
  by decide +kernel

private theorem block147 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false,true,true] = 4811856970449742173982166758096959065167170004435122871098361062058711056384 :=
  by decide +kernel

private theorem block148 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,false,false] = -3639724649681933120548935656373526039578890405137986551233950252687974989824 :=
  by decide +kernel

private theorem block149 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,false,true] = 3296051798371023074545483061571845516606872809206508818139060069001718661120 :=
  by decide +kernel

private theorem block150 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,true,false] = 3976527059245371454744686182482338133886068297513667029763515786016638107648 :=
  by decide +kernel

private theorem block151 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true,true,true] = -3631565332274616314043879615602683324423213896924772904733600553039256616960 :=
  by decide +kernel

private theorem block152 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,false,false] = -7934650641929614552885675911673857335155851620567022971121810905767511851008 :=
  by decide +kernel

private theorem block153 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,false,true] = 7584609886880208526422616267058415760832147128029805021580541990779058388992 :=
  by decide +kernel

private theorem block154 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,true,false] = 8260816372882959992255094045067777465314163210849145430196535754477356974080 :=
  by decide +kernel

private theorem block155 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false,true,true] = -7909495064745154409810725304116993954718421373764896878916640946501088968704 :=
  by decide +kernel

theorem Reflected21.blockSum0Part12 :
    (flags12.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      1279240744299831651822925583613179095211826239352410554536996216552554496 := by
  simp only [flags12, List.map_cons, List.map_nil,
    block144, block145, block146, block147, block148, block149, block150, block151, block152, block153, block154, block155]
  decide +kernel
