import Reflected20Data

open Reflected20

private theorem block80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,false,false] = 4059154830342773297822185443743214361084549618396968677736972288 :=
  by decide +kernel

private theorem block81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,false,true] = -4192070627085237479973478799646022006526477994177764950089400320 :=
  by decide +kernel

private theorem block82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,true,false] = -4053128811742642680118252272112626523596671133170354661418336256 :=
  by decide +kernel

private theorem block83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,true,true] = 4191993437562662022427198722171920236652839554949622298404978688 :=
  by decide +kernel

private theorem block84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,false,false] = -6575449804094806248050549139095728369100054385021034543290777600 :=
  by decide +kernel

private theorem block85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,false,true] = 6685484737221159759361554737932975614794366875691696849965547520 :=
  by decide +kernel

private theorem block86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,true,false] = 6616827471366916524187897747402454064686240353355376590447443968 :=
  by decide +kernel

private theorem block87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true,true,true] = -6732702916848888026309380956087746072538694585295426521323798528 :=
  by decide +kernel

private theorem block88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,false,false] = -9630130943484438152815395573728263279174641238195924241146183680 :=
  by decide +kernel

private theorem block89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,false,true] = 9750072349772239274594252620123333629722531480399933386373726208 :=
  by decide +kernel

private theorem block90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,true,false] = 9670449354664998325421361315111092501079885710056547621737070592 :=
  by decide +kernel

private theorem block91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false,true,true] = -9796239314110241080990245957198371005878526363099810732147998720 :=
  by decide +kernel

private theorem block92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,false,false] = 12128580164101688380417137150035672551355409247110084740385865728 :=
  by decide +kernel

private theorem block93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,false,true] = -12225200907844923734508002237346115494019292480020996063909380096 :=
  by decide +kernel

private theorem block94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,true,false] = -12215436396703707967811283594955862604978354533002470830018396160 :=
  by decide +kernel

private theorem block95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true,true,true] = 12317807588382948782360111003786591373278486161101548880547282944 :=
  by decide +kernel

theorem Reflected20.blockSum0Part5 :
    (flags5.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      10211500500996015110210136518976841596289077996502254616576 := by
  simp only [flags5, List.map_cons, List.map_nil,
    block80, block81, block82, block83, block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95]
  decide +kernel
