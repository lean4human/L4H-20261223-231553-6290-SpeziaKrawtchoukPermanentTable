import Reflected16Data

open Reflected16

private theorem block24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false] = -1845637242070194658126588745912277316096 :=
  by decide +kernel

private theorem block25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true] = 1847681251958001272622793784283103923712 :=
  by decide +kernel

private theorem block26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false] = 1803342709182238376262763061050269273600 :=
  by decide +kernel

private theorem block27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true] = -1803184887574980400321122908716820869632 :=
  by decide +kernel

private theorem block28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false] = 1212009426604896595060910094412196122112 :=
  by decide +kernel

private theorem block29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true] = -1214912272969802757254126927112738910720 :=
  by decide +kernel

private theorem block30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false] = -1181394572022636789462163918470300889600 :=
  by decide +kernel

private theorem block31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true] = 1182102216359342035017071898668573683200 :=
  by decide +kernel

theorem Reflected16.blockSum0Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      6629466863673799536338202005016576 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block24, block25, block26, block27, block28, block29, block30, block31]
  decide +kernel
