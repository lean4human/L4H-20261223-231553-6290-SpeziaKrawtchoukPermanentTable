import Reflected20Data

open Reflected20

private theorem block112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,false,false] = -7033581094926757837014473295371963398942393510829770592535707648 :=
  by decide +kernel

private theorem block113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,false,true] = 7021485908006124836884880487747283151004829011694069427415810048 :=
  by decide +kernel

private theorem block114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,true,false] = 6987892868043926619545611675369983465449810313956383797509357568 :=
  by decide +kernel

private theorem block115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false,true,true] = -6980565792933838493852431898857093182202017563398221491192463360 :=
  by decide +kernel

private theorem block116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,false,false] = 7691522030826102833436260208896306507597177358086302146483978240 :=
  by decide +kernel

private theorem block117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,false,true] = -7668825700077648885249698214847465133973679647347347427048816640 :=
  by decide +kernel

private theorem block118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,true,false] = -7662480574761692331590814498961198416161056320579165806709964800 :=
  by decide +kernel

private theorem block119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true,true,true] = 7644434727972856156245699289617450771678407765595425502450941952 :=
  by decide +kernel

private theorem block120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,false,false] = 11770811090134961700992472733272261722065614125682598119940816896 :=
  by decide +kernel

private theorem block121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,false,true] = -11734543995431362447727517218632445075108427732777031954669240320 :=
  by decide +kernel

private theorem block122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,true,false] = -11788860277367296096086870160646218251171072930668947972577820672 :=
  by decide +kernel

private theorem block123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,true,true] = 11757050778792674285858366973151611552489664696066720954098647040 :=
  by decide +kernel

private theorem block124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,false,false] = -12397044403174219841171456577349879681701443439022452839987281920 :=
  by decide +kernel

private theorem block125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,false,true] = 12349092378031483098481195575229442169259393239169574642531696640 :=
  by decide +kernel

private theorem block126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,true,false] = 12431006806319487705730735443479731833723376797699052649280700416 :=
  by decide +kernel

private theorem block127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,true,true] = -12387404290182753267563964107961007435705251622298624613270159360 :=
  by decide +kernel

theorem Reflected20.blockSum0Part7 :
    (flags7.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -9540727951963082003585863199401697069458971435458279505920 := by
  simp only [flags7, List.map_cons, List.map_nil,
    block112, block113, block114, block115, block116, block117, block118, block119, block120, block121, block122, block123, block124, block125, block126, block127]
  decide +kernel
