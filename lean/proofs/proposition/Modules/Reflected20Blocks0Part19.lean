import Reflected20Data

open Reflected20

private theorem block304 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,false,false] = -12124294314788342071147911500712452448697611349601936161544393528967168 :=
  by decide +kernel

private theorem block305 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,false,true] = 12032080438038955378116426205604270600369251194620754221588906967564288 :=
  by decide +kernel

private theorem block306 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,true,false] = 12404112587003549319604002521717634034287416471601623066398346604183552 :=
  by decide +kernel

private theorem block307 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,true,true] = -12312207139295512458021350679552308566043348289983292889050948567040000 :=
  by decide +kernel

private theorem block308 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,false,false] = 11520611257660259025232611804795600021672777709459265306610105713688576 :=
  by decide +kernel

private theorem block309 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,false,true] = -11428561855629012708326426266593322005902580788285803855390929303109632 :=
  by decide +kernel

private theorem block310 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,true,false] = -11799517402503350613928967115484892388967128894042704776347728857792512 :=
  by decide +kernel

private theorem block311 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,true,true] = 11707777071518292920013716066149145005627305094309584954073430435561472 :=
  by decide +kernel

private theorem block312 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,false,false] = 12909020451693841504334743421993618320161447681030027691421463478272000 :=
  by decide +kernel

private theorem block313 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,false,true] = -12816871428234853360197004178501817884562453970264127250358950357368832 :=
  by decide +kernel

private theorem block314 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,true,false] = -13190342706594441186595846145578493925525916451809922071141798952042496 :=
  by decide +kernel

private theorem block315 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,true,true] = 13098502567110167585936134488400696631841477543412230616500374662545408 :=
  by decide +kernel

private theorem block316 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,false,false] = -12299249337030904133707414236701028404073430369873565820143232123666432 :=
  by decide +kernel

private theorem block317 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,false,true] = 12207260495531465729961287551424749597594062198216025911561283436544000 :=
  by decide +kernel

private theorem block318 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,true,false] = 12579665090684256709430307870091312310739310920104865982328132761288704 :=
  by decide +kernel

private theorem block319 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,true,true] = -12487985774888105944333681945908176575978044083311581711670193934041088 :=
  by decide +kernel

theorem Reflected20.blockSum0Part19 :
    (flags19.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      276265696370627861144534322542534615581443214833868435619840 := by
  simp only [flags19, List.map_cons, List.map_nil,
    block304, block305, block306, block307, block308, block309, block310, block311, block312, block313, block314, block315, block316, block317, block318, block319]
  decide +kernel
