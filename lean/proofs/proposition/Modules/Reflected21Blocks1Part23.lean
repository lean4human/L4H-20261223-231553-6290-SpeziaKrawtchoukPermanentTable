import Reflected21Data

open Reflected21

private theorem block276 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,true,false,false] = 1052964473895815210853726309735867918512143245081975690767294928110701309329408 :=
  by decide +kernel

private theorem block277 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,true,false,true] = -1071714881042473822343291772099241099112502482806179260795998310546613255274496 :=
  by decide +kernel

private theorem block278 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,true,true,false] = -991538738252434576980523185206333083407204789282994034359690330309935715319808 :=
  by decide +kernel

private theorem block279 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,true,true,true] = 1010246010310948805195943535892190102910674750420459285339506397384823057416192 :=
  by decide +kernel

private theorem block280 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,false,false,false] = 782266941817829651382111768411742018338582137195955731960894070429980307750912 :=
  by decide +kernel

private theorem block281 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,false,false,true] = -800988800142320143971118779573414090776779814843490508302486936112686346272768 :=
  by decide +kernel

private theorem block282 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,false,true,false] = -720859683795415574169958019044919147452733694205235094313092671283559850311680 :=
  by decide +kernel

private theorem block283 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,false,true,true] = 739538368489813283323057772463641201984318116436563681341457452907840992706560 :=
  by decide +kernel

private theorem block284 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,true,false,false] = -891490449828930251061503638194642422626644325041847374202842368339516552380416 :=
  by decide +kernel

private theorem block285 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,true,false,true] = 910270123098204521984849747636132206122027060976488217480830631996956390457344 :=
  by decide +kernel

private theorem block286 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,true,true,false] = 829882232021751550053128044935943337395344483798815511850002172027729745018880 :=
  by decide +kernel

private theorem block287 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,true,true,true] = -848618634014765378559362624552481860430083504866175372891384267036851559202816 :=
  by decide +kernel

theorem Reflected21.blockSum1Part23 :
    (flags23.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -43037441976724292940839595514918542858817135663526125509230771131476082688 := by
  simp only [flags23, List.map_cons, List.map_nil,
    block276, block277, block278, block279, block280, block281, block282, block283, block284, block285, block286, block287]
  decide +kernel
