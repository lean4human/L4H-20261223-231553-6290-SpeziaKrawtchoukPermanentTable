import Reflected21Data

open Reflected21

private theorem block348 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,true,false,false] = 2111469481537114681601980738065080851721896222126567336741493462424940726714368 :=
  by decide +kernel

private theorem block349 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,true,false,true] = -2126876103506945637679856607850622142318490014577618152898395367027357513678848 :=
  by decide +kernel

private theorem block350 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,true,true,false] = -2051270755771927802811255140757111024750755641036676402775743215060530612928512 :=
  by decide +kernel

private theorem block351 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,true,true,true] = 2066666396405630942827941872943114223395870684425132123328295522170598902988800 :=
  by decide +kernel

private theorem block352 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,false,false,false] = 1422956838144017861903581353076912504333255825206657540988215229220406178086912 :=
  by decide +kernel

private theorem block353 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,false,false,true] = -1438377544425980185171811285863487499345271711458732772680895764911844306714624 :=
  by decide +kernel

private theorem block354 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,false,true,false] = -1362655017708205855466543454352384920997106614844724818041468125845624545345536 :=
  by decide +kernel

private theorem block355 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,false,true,true] = 1378063580160386894822243800193892599873102036524004788240798916383917295534080 :=
  by decide +kernel

private theorem block356 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,true,false,false] = -1526004521481732669053795242862609599700904934736899634952971075215291620261888 :=
  by decide +kernel

private theorem block357 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,true,false,true] = 1541441234380343670964874719619422555084822547711477610432517266295375181905920 :=
  by decide +kernel

private theorem block358 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,true,true,false] = 1465510289980392616330961242841255750152294330488440083150487077549397659090944 :=
  by decide +kernel

private theorem block359 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,true,true,true] = -1480934752538225366206732074184096420364412568349127669762899660936936895283200 :=
  by decide +kernel

theorem Reflected21.blockSum1Part29 :
    (flags29.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -10874825130847938410079130633122915699838521499968230565734952949549891584 := by
  simp only [flags29, List.map_cons, List.map_nil,
    block348, block349, block350, block351, block352, block353, block354, block355, block356, block357, block358, block359]
  decide +kernel
