import Reflected20Data

open Reflected20

private theorem block272 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,false,false] = 10710781004404828584006068323307843520853764975759300647546626020212736 :=
  by decide +kernel

private theorem block273 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,false,true] = -10613774211783029541531399458447678075935540574908469732248604261744640 :=
  by decide +kernel

private theorem block274 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,true,false] = -10995020454105037086768670572886699007072438520103897274008902725271552 :=
  by decide +kernel

private theorem block275 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false,true,true] = 10898296916847647051808582758740942754708989339123709338739216083845120 :=
  by decide +kernel

private theorem block276 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,false,false] = -10106098895491956463423972465192835427340345078810027481200230892830720 :=
  by decide +kernel

private theorem block277 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,false,true] = 10009239573481240116250057519919147065248683768545913908719657903194112 :=
  by decide +kernel

private theorem block278 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,true,false] = 10389393483850391970149930650764211198861898311042884223023811374612480 :=
  by decide +kernel

private theorem block279 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,true,true] = -10292818060774985415275158244155690739232930801068948279632941174226944 :=
  by decide +kernel

private theorem block280 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,false,false] = -11498994075706903110508242200680969474263032329422981294880777215934464 :=
  by decide +kernel

private theorem block281 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,false,true] = 11402150028293837546926186035944879497756773925131041280430486837002240 :=
  by decide +kernel

private theorem block282 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,true,false] = 11784809897771616397996701887242020983690263673418518759488483422633984 :=
  by decide +kernel

private theorem block283 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,true,true] = -11688249565325555974060403191314198305099293147043006442299134624923648 :=
  by decide +kernel

private theorem block284 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,false,false] = 10888843400645736507926838856811976244937072264911223090856142653358080 :=
  by decide +kernel

private theorem block285 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,false,true] = -10792142535302099353532090185003850494051725582187078302104021700182016 :=
  by decide +kernel

private theorem block286 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,true,false] = -11173719971658524797368999588759945629997252882055006459497424814604288 :=
  by decide +kernel

private theorem block287 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,true,true] = 11077303464546650590724598958668941652373008057893286168223968298795008 :=
  by decide +kernel

theorem Reflected20.blockSum0Part17 :
    (flags17.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -306142976679970915041904234562104599773537848843644816064512 := by
  simp only [flags17, List.map_cons, List.map_nil,
    block272, block273, block274, block275, block276, block277, block278, block279, block280, block281, block282, block283, block284, block285, block286, block287]
  decide +kernel
