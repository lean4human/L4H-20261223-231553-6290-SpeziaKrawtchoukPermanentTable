import Reflected21Data

open Reflected21

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,false,false] = 691386394497496884028491781611997242125278354721530607096881269964800 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,false,true] = -725746681521814719451940651655665897045318564281839120494993514430464 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,true,false] = -659005353683568698875551904530899430973373270554246181636547595468800 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,true,true] = 691081618049744886042652392980083393331724458464879818868654205829120 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,false,false] = -654543481604956802434409900745482421971932143800056022555722430545920 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,false,true] = 676271265594948424822721765479040968260133937090582080592971227463680 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,true,false] = 630584536710074639066916439061315937829001066347302563124776225734656 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,true,true] = -651014250724516485368886643599235264830147462926419402044589190676480 :=
  by decide +kernel

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,false,false] = -331397949628862860807038021739756491782658196269102763387106214543360 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,false,true] = 388776647573678293320252379889026686461488206068528809293148059598848 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,true,false] = 301902562064519664802048478244475501745869505027291438353784808407040 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,true,true] = -356167369574065953542138305588101148933972932729398290086388436041728 :=
  by decide +kernel

theorem Reflected21.blockSum0Part4 :
    (flags4.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      2127937752677271603117809406799074216092957159053537124868415291392 := by
  simp only [flags4, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59]
  decide +kernel
