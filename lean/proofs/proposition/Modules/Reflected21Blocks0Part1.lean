import Reflected21Data

open Reflected21

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,false,false] = 42863898199607879294887956373932924591238256528279759574754394112 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,false,true] = -11447476641916374044325450927638003098293663437886584581924061184 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,true,false] = -75716787825921960818548128733612081334549762434594351517414719488 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,true,true] = 55108946137096390754946937437824761205871829307128512222710464512 :=
  by decide +kernel

private theorem block16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,false,false] = -2154176204866369939364223358454905410354109280173173135567073837056 :=
  by decide +kernel

private theorem block17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,false,true] = 2511564624789222627353158287012727790013792064843481298187377967104 :=
  by decide +kernel

private theorem block18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,true,false] = 1216822444311892944554602613091332636725659667321031239180851609600 :=
  by decide +kernel

private theorem block19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,true,true] = -1639486529195670840947368715367432868747192826290941223225201262592 :=
  by decide +kernel

private theorem block20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,false,false] = 2268086162371692449722621752642299117442682828680189971121907433472 :=
  by decide +kernel

private theorem block21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,false,true] = -2591902001310915865872010044716783644883137467584911588970050093056 :=
  by decide +kernel

private theorem block22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,true,false] = -1267440950414009142935770530069010723094162264717678560039579680768 :=
  by decide +kernel

private theorem block23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,true,true] = 1570677031731852542132433263352822085151603900734314087836213575680 :=
  by decide +kernel

theorem Reflected21.blockSum0Part1 :
    (flags1.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -75046842713439290169595418358443416380596717224760575777428209664 := by
  simp only [flags1, List.map_cons, List.map_nil,
    block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23]
  decide +kernel
