import Reflected21Data

open Reflected21

private theorem block432 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,false,false] = -294101883780751500476521937868566122561722241695376502987991039375974470778880 :=
  by decide +kernel

private theorem block433 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,false,true] = 296341675743428541942352495285687642039397702911175882181379137403166694309888 :=
  by decide +kernel

private theorem block434 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,true,false] = 267236785192347625980860444500092652276327819517108089817446186877079867359232 :=
  by decide +kernel

private theorem block435 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,true,true] = -269458759113197452501604052386000843779779934962926290651127435366209400340480 :=
  by decide +kernel

private theorem block436 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,false,false] = 333646824412229141359891375294117052091741561407673844617265574338075142651904 :=
  by decide +kernel

private theorem block437 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,false,true] = -335951659111558915825907283264130347937927462246395882517332246687683595730944 :=
  by decide +kernel

private theorem block438 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,true,false] = -306658594824776868076891078745698612236486419939737968250454040539347185303552 :=
  by decide +kernel

private theorem block439 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,true,true] = 308945531757715915171875061480423700942247626657014056567516492085605955534848 :=
  by decide +kernel

private theorem block440 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,false,false] = 284618597543102945085273090722372359452397349993047953168015195552265751494656 :=
  by decide +kernel

private theorem block441 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,false,true] = -286824966979723807010652906084210060863373805416265614650414090249193167781888 :=
  by decide +kernel

private theorem block442 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,true,false] = -257489638466517821520455611340265060527894939607331838987645288629916292612096 :=
  by decide +kernel

private theorem block443 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,true,true] = 259678006560947799634823022667340274757406131339569330617519328585752007147520 :=
  by decide +kernel

theorem Reflected21.blockSum0Part36 :
    (flags36.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -18081066754396236957379738837366347666612042444941075822226006378694049792 := by
  simp only [flags36, List.map_cons, List.map_nil,
    block432, block433, block434, block435, block436, block437, block438, block439, block440, block441, block442, block443]
  decide +kernel
