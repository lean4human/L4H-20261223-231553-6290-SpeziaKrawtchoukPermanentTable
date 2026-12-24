import Reflected21Data

open Reflected21

private theorem block36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,true,false,false] = 1050465404086983614587272322918260791405006265378911471728276543635456 :=
  by decide +kernel

private theorem block37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,true,false,true] = -987242881756053296599641219613297394751488887572682636584443814346752 :=
  by decide +kernel

private theorem block38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,true,true,false] = -1149890188408760173677473823972210235104620334649287479688284445081600 :=
  by decide +kernel

private theorem block39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,true,true,true] = 1084743819192207764615021176476067860659749854511025793082996971012096 :=
  by decide +kernel

private theorem block40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,false,false,false] = 668240776356547043323964944375840362048114001818768498105892378509312 :=
  by decide +kernel

private theorem block41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,false,false,true] = -635051836566228946032533271603228679067898160249341891520849866915840 :=
  by decide +kernel

private theorem block42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,false,true,false] = -799467071718999588297332934638314577968852939194685076850471409287168 :=
  by decide +kernel

private theorem block43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,false,true,true] = 762165204123238151766577923461589814632859743380104568375866319437824 :=
  by decide +kernel

private theorem block44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,true,false,false] = -568460821619541927945281550455393145171371902480587716275000993382400 :=
  by decide +kernel

private theorem block45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,true,false,true] = 523205587024001574417931044644550629262371811862530801006362996244480 :=
  by decide +kernel

private theorem block46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,true,true,false] = 695072492040141730916500714492122510683272886799219949985843946455040 :=
  by decide +kernel

private theorem block47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,true,true,true] = -646822836041218476454385049006832552616291403299646721658969697288192 :=
  by decide +kernel

theorem Reflected21.blockSum1Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -3042353287682529379379722920844615989149063695670440292781071007744 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47]
  decide +kernel
