import Reflected16Data

open Reflected16

private theorem block16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false] = -49921570904897914267278649545078477312 :=
  by decide +kernel

private theorem block17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true] = 42209974642400079060383874356269174272 :=
  by decide +kernel

private theorem block18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false] = 94541922515460577913204336214775303680 :=
  by decide +kernel

private theorem block19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true] = -89607851418766735499346090961221677568 :=
  by decide +kernel

private theorem block20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false] = 624534069672315935071359993720729046528 :=
  by decide +kernel

private theorem block21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true] = -616192309914042019308335274555668132352 :=
  by decide +kernel

private theorem block22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false] = -654312565414341589178193283434468045312 :=
  by decide +kernel

private theorem block23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true] = 648741114645853093751826227481556815360 :=
  by decide +kernel

theorem Reflected16.blockSum0Part2 :
    (flags2.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -7216176018572456378866723105992704 := by
  simp only [flags2, List.map_cons, List.map_nil,
    block16, block17, block18, block19, block20, block21, block22, block23]
  decide +kernel
