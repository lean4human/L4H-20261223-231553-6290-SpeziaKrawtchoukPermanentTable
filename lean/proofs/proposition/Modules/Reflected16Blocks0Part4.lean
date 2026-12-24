import Reflected16Data

open Reflected16

private theorem block32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false] = -61726981345024061902536698928620467622400 :=
  by decide +kernel

private theorem block33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true] = 61500207413590307152135806507830380531200 :=
  by decide +kernel

private theorem block34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false] = 61467580897799649501355231094498353270272 :=
  by decide +kernel

private theorem block35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true] = -61238436567565640572885913122753476784640 :=
  by decide +kernel

private theorem block36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false] = 59728495125493638733582642197945511300608 :=
  by decide +kernel

private theorem block37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true] = -59483850368160359668012361508864468939264 :=
  by decide +kernel

private theorem block38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false] = -59495522165941064544166030370081146237440 :=
  by decide +kernel

private theorem block39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true] = 59248524835911169807600935025204872302080 :=
  by decide +kernel

theorem Reflected16.blockSum0Part4 :
    (flags4.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      17826103638507073610895159557820416 := by
  simp only [flags4, List.map_cons, List.map_nil,
    block32, block33, block34, block35, block36, block37, block38, block39]
  decide +kernel
