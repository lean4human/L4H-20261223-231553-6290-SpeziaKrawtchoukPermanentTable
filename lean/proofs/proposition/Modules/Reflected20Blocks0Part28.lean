import Reflected20Data

open Reflected20

private theorem block448 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,false,false] = -4216951520142478870044879799272177479908217683271564525422185323429888 :=
  by decide +kernel

private theorem block449 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,false,true] = 4153606148887699049444781273784843658370698098394975748962770369904640 :=
  by decide +kernel

private theorem block450 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,true,false] = 4497249807974378408280185680130092446614750166540662089513508083335168 :=
  by decide +kernel

private theorem block451 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,true,true] = -4434046000193110511207442586524159680613284866374054039629733858115584 :=
  by decide +kernel

private theorem block452 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,false,false] = 3814077881834368484388881915745091340993787749935153846835133001236480 :=
  by decide +kernel

private theorem block453 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,false,true] = -3750655219791228445508863098664765641615782040955365984553020602449920 :=
  by decide +kernel

private theorem block454 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,true,false] = -4093202787125306951657182031369432390830941225511946844969779047956480 :=
  by decide +kernel

private theorem block455 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,true,true] = 4029922312545773789127560029978432967546847713386380508810976251871232 :=
  by decide +kernel

private theorem block456 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,false,false] = 4671542502036867059363667147671803643419516719896747545540370330812416 :=
  by decide +kernel

private theorem block457 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,false,true] = -4608388813425937041991030299802851975223341648096351798500227578593280 :=
  by decide +kernel

private theorem block458 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,true,false] = -4953008760761052974977965527086119582309889772022666895152046776778752 :=
  by decide +kernel

private theorem block459 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,true,true] = 4889996892831030377866875090598767634979052146865841536716855480156160 :=
  by decide +kernel

private theorem block460 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,false,false] = -4265779000433956686385931460439818911470825955991872547502530213445632 :=
  by decide +kernel

private theorem block461 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,false,true] = 4202543788187242861480892214749857919875121494639217122386124241633280 :=
  by decide +kernel

private theorem block462 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,true,false] = 4546078337914617595440014207866245824800751656431926171141915321303040 :=
  by decide +kernel

private theorem block463 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,true,true] = -4482985570097440658074936534161664426803581228020176266596188243886080 :=
  by decide +kernel

theorem Reflected20.blockSum0Part28 :
    (flags28.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      241465485544626223204145347824661325846905667581941435596800 := by
  simp only [flags28, List.map_cons, List.map_nil,
    block448, block449, block450, block451, block452, block453, block454, block455, block456, block457, block458, block459, block460, block461, block462, block463]
  decide +kernel
