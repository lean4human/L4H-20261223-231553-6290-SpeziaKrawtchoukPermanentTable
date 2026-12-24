import Reflected21Data

open Reflected21

private theorem block36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,false,false] = 1286798388970725419489570344925876681284266985763385439308497339547648 :=
  by decide +kernel

private theorem block37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,false,true] = -1249604204137288007380909267447497550520591819459306270994191735586816 :=
  by decide +kernel

private theorem block38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,true,false] = -1400880361194581238199209784522140735972312461339322320896845026426880 :=
  by decide +kernel

private theorem block39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,true,true] = 1360572850498181825790774219886782537780457597802936354195339703484416 :=
  by decide +kernel

private theorem block40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,false,false] = 683785400432018277304700715707598955183381948134948072144345363382272 :=
  by decide +kernel

private theorem block41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,false,true] = -676837975828972403506070123762299832485335510166737461719460405575680 :=
  by decide +kernel

private theorem block42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,true,false] = -824164175807403840357965816574838708321119477595920636829038488322048 :=
  by decide +kernel

private theorem block43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,true,true] = 811901468591365983854745398484742793992918791180905339189503035703296 :=
  by decide +kernel

private theorem block44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,false,false] = -699996292437179500367732478126694429917924659834645039585682385797120 :=
  by decide +kernel

private theorem block45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,false,true] = 682547075359461324386600194977705319650378292626767723281960434401280 :=
  by decide +kernel

private theorem block46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,true,false] = 835296146790943732917719141199588637384676702470186107930516117258240 :=
  by decide +kernel

private theorem block47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,true,true] = -813652423337386249175440896743954911903549912682969708176401877696512 :=
  by decide +kernel

theorem Reflected21.blockSum0Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -4234102100114675243218351995131243844753523099772402151457925627904 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47]
  decide +kernel
