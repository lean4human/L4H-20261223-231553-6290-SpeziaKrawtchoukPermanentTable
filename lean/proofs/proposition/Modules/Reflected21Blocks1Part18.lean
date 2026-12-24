import Reflected21Data

open Reflected21

private theorem block216 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,false,false,false] = 1783355978594585344845937589670346175492111980165355038480724961532789653504 :=
  by decide +kernel

private theorem block217 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,false,false,true] = -1627112968830501084687329787047897540137008197142716282650303604123605401600 :=
  by decide +kernel

private theorem block218 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,false,true,false] = -1788731349147837319547231965873729725698792867983381568116375077105935843328 :=
  by decide +kernel

private theorem block219 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,false,true,true] = 1631906520971516454499383177703555593269271879652800072118535209947129446400 :=
  by decide +kernel

private theorem block220 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,true,false,false] = -1502241528175857427809044952201431828465449230422177518359200827918547681280 :=
  by decide +kernel

private theorem block221 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,true,false,true] = 1345571220297988899740296199732635516810122987252420587118216466498200797184 :=
  by decide +kernel

private theorem block222 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,true,true,false] = 1506615273507953288704946243366881818447590486733778144225728090602345594880 :=
  by decide +kernel

private theorem block223 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,true,true,true] = -1349364106454107817345919000315070035305701011640409965136582464918624665600 :=
  by decide +kernel

private theorem block224 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,false,false,false] = -4882973912327534944643307869030672884981804877072801876476760320003119513600 :=
  by decide +kernel

private theorem block225 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,false,false,true] = 4723077394871324727429423503903364192902243218888495752433029919688601108480 :=
  by decide +kernel

private theorem block226 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,false,true,false] = 4854853686168162893141064335168461744761647908654267884127829496287817891840 :=
  by decide +kernel

private theorem block227 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,false,true,true] = -4694320337527207372013818809467477982133342999843415185245925526553652887552 :=
  by decide +kernel

theorem Reflected21.blockSum1Part18 :
    (flags18.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      635871948485642314398665608965044960889277242215082518916323933398499328 := by
  simp only [flags18, List.map_cons, List.map_nil,
    block216, block217, block218, block219, block220, block221, block222, block223, block224, block225, block226, block227]
  decide +kernel
