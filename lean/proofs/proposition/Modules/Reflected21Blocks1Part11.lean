import Reflected21Data

open Reflected21

private theorem block132 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,true,false,false] = 6279879628564563342100353509898185566180051352989358120805601979733639168000 :=
  by decide +kernel

private theorem block133 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,true,false,true] = -5922664679261699421461841192776680116490329949645388649275708970509247971328 :=
  by decide +kernel

private theorem block134 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,true,true,false] = -6668521913846804187879344253085314377830628639913908671050929943409443471360 :=
  by decide +kernel

private theorem block135 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,true,true,true] = 6309943480020343768487929406415895735618326580608994923769786541163568693248 :=
  by decide +kernel

private theorem block136 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,false,false,false] = 10983822989281566064848047273228310159607439716592712944466460281762761146368 :=
  by decide +kernel

private theorem block137 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,false,false,true] = -10619923770600741021747727719462305575207859802498899017034371607639044915200 :=
  by decide +kernel

private theorem block138 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,false,true,false] = -11361388740594311718786381570866809329676480776596087919454059958512742563840 :=
  by decide +kernel

private theorem block139 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,false,true,true] = 10996134680926793276669083547454056720027162954170950597023404355501886013440 :=
  by decide +kernel

private theorem block140 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,true,false,false] = -9658078526960456550372497762723823597127725268143502149207368594319986393088 :=
  by decide +kernel

private theorem block141 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,true,false,true] = 9294007837148706275701166130170552218627533040723025227428764257732591091712 :=
  by decide +kernel

private theorem block142 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,true,true,false] = 10033441872728189453946140946622810966822540274429563485342114530926138490880 :=
  by decide +kernel

private theorem block143 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,true,true,true] = -9668017636392706865397432637981817894455461206254557104345530688194845081600 :=
  by decide +kernel

theorem Reflected21.blockSum1Part11 :
    (flags11.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -1364778986557583892504323106939523905431723537738211531837815764725792768 := by
  simp only [flags11, List.map_cons, List.map_nil,
    block132, block133, block134, block135, block136, block137, block138, block139, block140, block141, block142, block143]
  decide +kernel
