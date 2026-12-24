import Reflected21Data

open Reflected21

private theorem block252 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,false,false] = 5860953608360771251236130902608795640206142010086598801776297547845995593728 :=
  by decide +kernel

private theorem block253 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,false,true] = -5700876484862614006120596311170342177971735410756324757446485937108186824704 :=
  by decide +kernel

private theorem block254 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,true,false] = -5799421944127227920445986442941005802999666943519094752060240374775062462464 :=
  by decide +kernel

private theorem block255 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,true,true] = 5638758694585807591756192627498325754335541684378747164583667541902475919360 :=
  by decide +kernel

private theorem block256 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,false,false] = 410257319849215138746500391289694759369089590455668978071584551653670605815808 :=
  by decide +kernel

private theorem block257 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,false,true] = -428911502188363958069420731350777574023214821375319504020194255485364858781696 :=
  by decide +kernel

private theorem block258 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,true,false] = -350977531417680547403751006935738105060086307600989583279992559437390874148864 :=
  by decide +kernel

private theorem block259 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,true,true] = 369589076463123640540238349616134990264874444671010989401671315534328207769600 :=
  by decide +kernel

private theorem block260 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,false,false] = -519516483736153113014569983838143108933029979055595990557200064604804680253440 :=
  by decide +kernel

private theorem block261 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,false,true] = 538227588753785681779866685984119660035992815718104551940748447948717317685248 :=
  by decide +kernel

private theorem block262 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,true,false] = 460035196968127541875886074578280775267927559007540044591349836910081911816192 :=
  by decide +kernel

private theorem block263 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,true,true] = -478703573370849445730033294385385538092724184335373775270707677913848683167744 :=
  by decide +kernel

theorem Reflected21.blockSum0Part21 :
    (flags21.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -494804838324358857774265818367757600601174764362665887166616745831038976 := by
  simp only [flags21, List.map_cons, List.map_nil,
    block252, block253, block254, block255, block256, block257, block258, block259, block260, block261, block262, block263]
  decide +kernel
