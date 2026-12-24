import Reflected21Data

open Reflected21

private theorem block384 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,false,false] = 63140542195654706723356444877088175909552110345315386638206473200203693293568 :=
  by decide +kernel

private theorem block385 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,false,true] = -59814991165741617890712801120306796057088310569435168525280449020221718528000 :=
  by decide +kernel

private theorem block386 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,true,false] = -89962503085643950064872772480323054506514670764559371716684176896921876561920 :=
  by decide +kernel

private theorem block387 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,true,true] = 86656958912596273385315073260362485505435358578666446703223500155883502960640 :=
  by decide +kernel

private theorem block388 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,false,false] = -20410471636491953759590034741365360804389617428908305170293215385303673470976 :=
  by decide +kernel

private theorem block389 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,false,true] = 17019869842027140757124355098594890358656108572729377374862948993972192673792 :=
  by decide +kernel

private theorem block390 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,true,false] = 47362837872123995465380969150868068902951496403078571892812923714621197516800 :=
  by decide +kernel

private theorem block391 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,true,true] = -43992325281222945888451837090042801376892448937082412552035607956479379767296 :=
  by decide +kernel

private theorem block392 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,false,false] = -89434378550719493232885193178931023289419866407423196916989577103345482465280 :=
  by decide +kernel

private theorem block393 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,false,true] = 86138328411508902368826073035653888250168740716937292880795302931250785812480 :=
  by decide +kernel

private theorem block394 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,true,false] = 116493692427680840117870203792681329926456510576120791634024389117000776941568 :=
  by decide +kernel

private theorem block395 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,true,true] = -113217820453281001193979121812363515314212578965747714598681092904946185011200 :=
  by decide +kernel

theorem Reflected21.blockSum0Part32 :
    (flags32.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -20260511509103212618641208083712495297167880308302356038581154286166605824 := by
  simp only [flags32, List.map_cons, List.map_nil,
    block384, block385, block386, block387, block388, block389, block390, block391, block392, block393, block394, block395]
  decide +kernel
