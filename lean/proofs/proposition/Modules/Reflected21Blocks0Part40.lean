import Reflected21Data

open Reflected21

private theorem block480 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,false,false] = -610907038063558586030279359257213382239187348659913851201331189930095645032448 :=
  by decide +kernel

private theorem block481 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,false,true] = 614868836535025875512234087767431504700552788371153678077697830813901688668160 :=
  by decide +kernel

private theorem block482 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,true,false] = 580899878685667371407857303783126690298301358479859991986316375942573900955648 :=
  by decide +kernel

private theorem block483 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,true,true] = -584870704883594877527230760883885107269996380120849297795126364528812591415296 :=
  by decide +kernel

private theorem block484 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,false,false] = 661202761099982841931441443103846896798059947615058558567375141549368072470528 :=
  by decide +kernel

private theorem block485 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,false,true] = -665178320815583007292493168640571332818039758377661625227746415728200295383040 :=
  by decide +kernel

private theorem block486 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,true,false] = -631071401676939921639437515790446512073290459040762295337324023263325249863680 :=
  by decide +kernel

private theorem block487 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,true,true] = 635055899642039755365092154324328513953972669617716717743944432950718943461376 :=
  by decide +kernel

private theorem block488 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,false,false] = 568937589059990815550111075741761024061294965722592198849152221018603762221056 :=
  by decide +kernel

private theorem block489 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,false,true] = -572955756138975903808262261519929714356992872080152216684998654784484661002240 :=
  by decide +kernel

private theorem block490 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,true,false] = -538742299723124167990407735313872768658264993043360706205853475447867300642816 :=
  by decide +kernel

private theorem block491 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,true,true] = 542769339450186891867407858001656027834130815383992425750270899221171718324224 :=
  by decide +kernel

theorem Reflected21.blockSum0Part40 :
    (flags40.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      8783171117087346033121316231840230540733867673578522376777813552342761472 := by
  simp only [flags40, List.map_cons, List.map_nil,
    block480, block481, block482, block483, block484, block485, block486, block487, block488, block489, block490, block491]
  decide +kernel
