import Reflected21Data

open Reflected21

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,false,false,false] = 987425393151645467287005082504973493702350243780942849114112 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,false,false,true] = 264098412210897497899830909904635758469638262984497378099200 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,false,true,false] = -2620511509874615106470208996273859006557437599277986753806336 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,false,true,true] = -5660730928914492392056218646275566007986633509050813486465024 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,true,false,false] = 5872043513725792063880782574271592005648081017861060113203200 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,true,false,true] = 633175457187236806179209261708615161269099896377335319049011200 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,true,true,false] = 201885802323731794989295805184716286023559523517022632253849600 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,true,true,true] = -230471574961472529376543619829200612661986424221982154763010048 :=
  by decide +kernel

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,false,false,false] = -30409066831632463046671588142703803230410646247203542626224570368 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,false,false,true] = 19175720638536108527778140136478733711536618417468198551992401920 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,false,true,false] = 14936787125275218223369351899303718544395214317892470872578457600 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,false,true,true] = -14666665074425987725596418652606341940560905440564936568943411200 :=
  by decide +kernel

theorem Reflected21.blockSum1Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -10359792132817328721798012121539430304165769958319136273957126144 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11]
  decide +kernel
