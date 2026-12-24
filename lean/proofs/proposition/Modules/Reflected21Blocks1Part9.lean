import Reflected21Data

open Reflected21

private theorem block108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,true,false,false] = -13482690341501003612852765060900744320947762624996076787107141609586688 :=
  by decide +kernel

private theorem block109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,true,false,true] = -3255169162982847297575024520448356385628723923131903683518369565245440 :=
  by decide +kernel

private theorem block110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,true,true,false] = -71409731740779648072059145139557646975519938818901023706777203314262016 :=
  by decide +kernel

private theorem block111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,true,true,true] = 88687744195660176875857283113165062928050597154980429585468071262289920 :=
  by decide +kernel

private theorem block112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,false,false,false] = -13034969401763352903274281910455102035191801812486400896980853580627968 :=
  by decide +kernel

private theorem block113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,false,false,true] = 23812500055972529060415357963642783075349441443894585255332019846512640 :=
  by decide +kernel

private theorem block114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,false,true,false] = 73620423609911834647871713947525862026764662610300408082669632571310080 :=
  by decide +kernel

private theorem block115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,false,true,true] = -85250564892861079686891986995517786444426730867719393734500410934165504 :=
  by decide +kernel

private theorem block116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,true,false,false] = -129141595662866421990040020608356812293705112468269667749900619268227072 :=
  by decide +kernel

private theorem block117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,true,false,true] = 117565019032949342049630309362462877516415601261668993513454180121968640 :=
  by decide +kernel

private theorem block118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,true,true,false] = 64700312734844105121929344531768439909510909805555519186251434803855360 :=
  by decide +kernel

private theorem block119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,true,true,true] = -52287761230490903915956658303488342270171537095163922180808795481964544 :=
  by decide +kernel

theorem Reflected21.blockSum1Part9 :
    (flags9.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      523517196092730277054126379840234730499604665731546883581944851857408 := by
  simp only [flags9, List.map_cons, List.map_nil,
    block108, block109, block110, block111, block112, block113, block114, block115, block116, block117, block118, block119]
  decide +kernel
