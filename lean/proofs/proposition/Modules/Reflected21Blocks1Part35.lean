import Reflected21Data

open Reflected21

private theorem block420 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,true,false,false] = -153710130382060455708444117711142047652984615842239416811097186969850289848320 :=
  by decide +kernel

private theorem block421 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,true,false,true] = 156460283560893705621946905073859770920731957071724449085611094890547767148544 :=
  by decide +kernel

private theorem block422 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,true,true,false] = 125571304359431867844007624710312636835397973064311738277752800157769194799104 :=
  by decide +kernel

private theorem block423 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,true,true,true] = -128299066100941083888674089076190960372648334088661068225352892803018160865280 :=
  by decide +kernel

private theorem block424 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,false,false,false] = -105215524739374268504743005884418328839315510735549942475164238314845975347200 :=
  by decide +kernel

private theorem block425 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,false,false,true] = 107857565322747893262886631360162689802843523181518038495996950723715829596160 :=
  by decide +kernel

private theorem block426 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,false,true,false] = 76927109899076132443988382053411031148429520824413047553626139216047442493440 :=
  by decide +kernel

private theorem block427 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,false,true,true] = -79546665715007107152954798745067435145010589286339238283093700009123064578048 :=
  by decide +kernel

private theorem block428 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,true,false,false] = 146221590257176666776325964736831495279727879403317361464142719824052994703360 :=
  by decide +kernel

private theorem block429 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,true,false,true] = -148934379604412184780653927058669485436964643477758685292706576052646435618816 :=
  by decide +kernel

private theorem block430 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,true,true,false] = -117807673582237964915486885169022298263685279713156893789195929368414415486976 :=
  by decide +kernel

private theorem block431 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,true,true,true] = 120497894193588761029346893584783479381151010293895679047680186483576403918848 :=
  by decide +kernel

theorem Reflected21.blockSum1Part35 :
    (flags35.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      22307468881962027545577874850547657672890695475069048199367777811290914816 := by
  simp only [flags35, List.map_cons, List.map_nil,
    block420, block421, block422, block423, block424, block425, block426, block427, block428, block429, block430, block431]
  decide +kernel
