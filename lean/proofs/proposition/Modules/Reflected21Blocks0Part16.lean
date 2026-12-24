import Reflected21Data

open Reflected21

private theorem block192 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,false,false] = 563266856784856553042638944730932333502886098702356822937430524184179507200 :=
  by decide +kernel

private theorem block193 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,false,true] = -417848763682220126852161312392368093098638203243904050929681468693655060480 :=
  by decide +kernel

private theorem block194 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,true,false] = -599754602141667144035158514113625642389388901722253840655314739097059196928 :=
  by decide +kernel

private theorem block195 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,true,true] = 453734901695232828588930013114145326846853622219289104506922150291767820288 :=
  by decide +kernel

private theorem block196 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,false,false] = -247723797442462431432676848103018575841522420427152235572909018485452963840 :=
  by decide +kernel

private theorem block197 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,false,true] = 101944173057050939306545067662805318331182272504752767624931472854642327552 :=
  by decide +kernel

private theorem block198 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,true,false] = 283196977768195462067505026892020645152197941683627492371871004648835907584 :=
  by decide +kernel

private theorem block199 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,true,true] = -136816721925932568560088940080500718374801846258701752299310431785189376000 :=
  by decide +kernel

private theorem block200 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,false,false] = -1809231905462120886487020887742851165289314897426667951271884868992148439040 :=
  by decide +kernel

private theorem block201 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,false,true] = 1660202149618860332765993839632018963362289954512953191555472787913257779200 :=
  by decide +kernel

private theorem block202 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,true,false] = 1837856105066898172555987923346332142766947378276793153957229660091157839872 :=
  by decide +kernel

private theorem block203 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,true,true] = -1688232980828265084955994307969053974223290388146603056383001153578075160576 :=
  by decide +kernel

theorem Reflected21.blockSum0Part16 :
    (flags16.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      592392508426046004500004976836560745400610674489645841755919352260984832 := by
  simp only [flags16, List.map_cons, List.map_nil,
    block192, block193, block194, block195, block196, block197, block198, block199, block200, block201, block202, block203]
  decide +kernel
