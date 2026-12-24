import Reflected21Data

open Reflected21

private theorem block324 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,true,false,false] = 1877809989587006027059151286880250537230847810300588894355437265948890797965312 :=
  by decide +kernel

private theorem block325 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,true,false,true] = -1894219735841464099270404827078460898151997385550214613348135715421688166350848 :=
  by decide +kernel

private theorem block326 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,true,true,false] = -1816277779014357697643117202306159180342321998173537872034505874217069203947520 :=
  by decide +kernel

private theorem block327 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,true,true,true] = 1832674386115075001634766066925326976224216394496234978591072117759270891552768 :=
  by decide +kernel

private theorem block328 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,false,false,false] = 1613976939091295289317191821876623849660978418324540746051625821119799529308160 :=
  by decide +kernel

private theorem block329 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,false,false,true] = -1630477979399207086106309100913683197369141736677143601111443922950822186450944 :=
  by decide +kernel

private theorem block330 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,false,true,false] = -1552564308067207559192404994317985606740405126267885908804583194575611153612800 :=
  by decide +kernel

private theorem block331 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,false,true,true] = 1569052231108426537520882618346044156850263424431145870334227965969445779668992 :=
  by decide +kernel

private theorem block332 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,true,false,false] = -1720869447736529939502201186640314708757727720557255546928326559106851458252800 :=
  by decide +kernel

private theorem block333 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,true,false,true] = 1737384097626837083118606251301050112451567590524098074376691098742723394404352 :=
  by decide +kernel

private theorem block334 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,true,true,false] = 1659251655605335249334394945064324411012009546977494463815681675069318108282880 :=
  by decide +kernel

private theorem block335 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,true,true,true] = -1675753077215624408406831221228412800169433289924101054134222662491085356400640 :=
  by decide +kernel

theorem Reflected21.blockSum1Part27 :
    (flags27.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -13028140415602136275542091396348101144072096035568836481984153679023833088 := by
  simp only [flags27, List.map_cons, List.map_nil,
    block324, block325, block326, block327, block328, block329, block330, block331, block332, block333, block334, block335]
  decide +kernel
