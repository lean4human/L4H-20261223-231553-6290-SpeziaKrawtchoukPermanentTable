import Reflected17Data

open Reflected17

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false] = -164264468695598699036040029235314688000 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true] = -258931560071247141999217961251897344000 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false] = -17378497413058492349984380668914486476800 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true] = -73709418696366949070935476955821373390848 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false] = 24556511302738278197847783381061903319040 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true] = -388654392716636379344199944920318894669824 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false] = 1357044198077475428581274060996040191901696 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true] = -940648001621889216950079694449651379863552 :=
  by decide +kernel

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false] = -30319475711179127081696271446731771642642432 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true] = 30230866477474449723901846974982111761530880 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false] = 35501321567526427051167862602911126420193280 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true] = -34646589630059647387215978197914770493931520 :=
  by decide +kernel

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false] = 1642311539456201841960851321747922302795776 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true] = -3225207799121222022002403248050995229360128 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false] = -9099030585133757717474778235591447952752640 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true] = 9933745074999262737609426494821256323399680 :=
  by decide +kernel

theorem Reflected17.blockSum0Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -21271863133917030526556644434659761979392 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15]
  decide +kernel
