import Reflected21Data

open Reflected21

private theorem block144 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,false,false,false] = 4284549448316956129899893378967701764963899535415284057045224295048685813760 :=
  by decide +kernel

private theorem block145 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,false,false,true] = -3929811252254794173391053602562170885049409614745992604869913757801213067264 :=
  by decide +kernel

private theorem block146 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,false,true,false] = -4632890340263131047160381506158021230198717472968112029529235494281748152320 :=
  by decide +kernel

private theorem block147 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,false,true,true] = 4276828222773271070617056744776655183059892346095918062434123104785195335680 :=
  by decide +kernel

private theorem block148 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,true,false,false] = -3071948569256515785150145629556381834178080370218155301520397794367756042240 :=
  by decide +kernel

private theorem block149 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,true,false,true] = 2717004302748918584122674696700894767021896200323946090279252350960842833920 :=
  by decide +kernel

private theorem block150 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,true,true,false] = 3418095900068251478436110329449771564013651122686779016296256867603406913536 :=
  by decide +kernel

private theorem block151 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,true,true,true] = -3061829001594451843028912074526965003426629621295692414971119782034837340160 :=
  by decide +kernel

private theorem block152 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,false,false,false] = -7484831310057279776771302863165474020448124655133588085453717117709165002752 :=
  by decide +kernel

private theorem block153 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,false,false,true] = 7123433075063095588368171423819172209753378464261553005428064679276073451520 :=
  by decide +kernel

private theorem block154 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,false,true,false] = 7820081538237375618392421535086996760739012447355202508099706295741002547200 :=
  by decide +kernel

private theorem block155 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,false,true,true] = -7457369142055718871677816319693446414626814455662452684648435167175261552640 :=
  by decide +kernel

theorem Reflected21.blockSum1Part12 :
    (flags12.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      1312871725976972656716113138732861623953926114689618589808480045225738240 := by
  simp only [flags12, List.map_cons, List.map_nil,
    block144, block145, block146, block147, block148, block149, block150, block151, block152, block153, block154, block155]
  decide +kernel
