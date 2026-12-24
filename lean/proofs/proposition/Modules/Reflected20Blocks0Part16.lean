import Reflected20Data

open Reflected20

private theorem block256 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,false,false] = -12404455920446455510111978995804563052813793123628980044676958779342848 :=
  by decide +kernel

private theorem block257 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,false,true] = 12309517640129794960439999336733803501956245198982761777928763080704000 :=
  by decide +kernel

private theorem block258 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,true,false] = 12676147334045761368206905912187539896710641265641609827324496560783360 :=
  by decide +kernel

private theorem block259 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false,true,true] = -12581495508551075944606784445668554799814396860691255740959556087316480 :=
  by decide +kernel

private theorem block260 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,false,false] = 11802055666010994253289088944014763257017191362187257392775588478976000 :=
  by decide +kernel

private theorem block261 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,false,true] = -11707271482857076965626189149514478424567119402161491850703578649853952 :=
  by decide +kernel

private theorem block262 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,true,false] = -12072795823043219159902324905804643616560081785604609037886716934881280 :=
  by decide +kernel

private theorem block263 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true,true,true] = 11978298735057114454685869814246505488817703437757218509526352974053376 :=
  by decide +kernel

private theorem block264 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,false,false] = 13199622512700225081436173547181984278002665230299155370146730791141376 :=
  by decide +kernel

private theorem block265 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,false,true] = -13104848325740920692378292215707297222656638748729742645070176987381760 :=
  by decide +kernel

private theorem block266 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,true,false] = -13472929316120101490279091555053308921714735380441377833590701854556160 :=
  by decide +kernel

private theorem block267 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false,true,true] = 13378442040577559736955759698463654303715663488934940291199007635537920 :=
  by decide +kernel

private theorem block268 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,false,false] = -12591650190591115408919816352691640779565979062329898596268804344381440 :=
  by decide +kernel

private theorem block269 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,false,true] = 12497025805763552980044974575048745508262360573527070263139836792668160 :=
  by decide +kernel

private theorem block270 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,true,false] = 12864011360479113693405527661777681915005570951842225246657946729840640 :=
  by decide +kernel

private theorem block271 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true,true,true] = -12769674527103959736483585491020409649149745451487903784278995186483200 :=
  by decide +kernel

theorem Reflected20.blockSum0Part16 :
    (flags16.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      310191620156236378389781682645551694096979145263234219507712 := by
  simp only [flags16, List.map_cons, List.map_nil,
    block256, block257, block258, block259, block260, block261, block262, block263, block264, block265, block266, block267, block268, block269, block270, block271]
  decide +kernel
