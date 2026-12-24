import Reflected21Data

open Reflected21

private theorem block108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,false,false] = 94753029324355654692357502646089135466096524528603722846049439588548608 :=
  by decide +kernel

private theorem block109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,false,true] = -112669488904977401842624270882034895276849645826268274476165283836854272 :=
  by decide +kernel

private theorem block110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,true,false] = -175119083924395176996906077368534157762175575445343381453744186022952960 :=
  by decide +kernel

private theorem block111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,true,true] = 193557850363033396285669641884730175641046057283706425951898605495255040 :=
  by decide +kernel

private theorem block112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,false,false] = -124210315110214821564367706069799588870491492682188601844801285209980928 :=
  by decide +kernel

private theorem block113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,false,true] = 136800334526585099389276458800195267448855547862117051234944139919360000 :=
  by decide +kernel

private theorem block114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,true,false] = 178883058277052346674404414324976357952629984898777093199258383701508096 :=
  by decide +kernel

private theorem block115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,true,true] = -192292662531508907473748142317602732952336759383486016577942503924170752 :=
  by decide +kernel

private theorem block116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,false,false] = -1971896825629192831476459921516384874633809699396948116149074376261632 :=
  by decide +kernel

private theorem block117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,false,true] = -11350431508482089211183970499557292731566228102572480059254762280845312 :=
  by decide +kernel

private theorem block118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,true,false] = -56460804335013271685578434034644531034103666114188173436191928127324160 :=
  by decide +kernel

private theorem block119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,true,true] = 70585888304555414172505706247567441020597097561409160515871776348045312 :=
  by decide +kernel

theorem Reflected21.blockSum0Part9 :
    (flags9.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      505477655361049608328662809868794027068034881169577783773321274327040 := by
  simp only [flags9, List.map_cons, List.map_nil,
    block108, block109, block110, block111, block112, block113, block114, block115, block116, block117, block118, block119]
  decide +kernel
