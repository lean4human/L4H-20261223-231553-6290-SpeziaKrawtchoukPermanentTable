import Reflected21Data

open Reflected21

private theorem block120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,false,false] = 38841426033898135547535118670639862395207890607825995600900331252219904 :=
  by decide +kernel

private theorem block121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,false,true] = -55087490604493083186998241179727246302841502138363487136253585077043200 :=
  by decide +kernel

private theorem block122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,true,false] = -96998977854027675531782174813839259051086596516529960226971391228903424 :=
  by decide +kernel

private theorem block123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false,true,true] = 114033477121164799936350033127823126023175039245044669789424502880337920 :=
  by decide +kernel

private theorem block124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,false,false] = 70295823965805672627246298464699632464266880953723550410649666993520640 :=
  by decide +kernel

private theorem block125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,false,true] = -53367665538437134736598313526959158190087347258222457982088461634502656 :=
  by decide +kernel

private theorem block126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,true,false] = -8529926188457549745297245429024768655507774121050147259084762932838400 :=
  by decide +kernel

private theorem block127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true,true,true] = -9169184833987389561551474000851677676755981903324836530204542599430144 :=
  by decide +kernel

private theorem block128 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,false,false] = -8128124534693930858097676308296586330065013206910656361272641478828205539328 :=
  by decide +kernel

private theorem block129 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,false,true] = 7782410975169960668003660138620129057554823328093891094574977304137144729600 :=
  by decide +kernel

private theorem block130 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,true,false] = 8508651589121790543630181537926959184298439785360672831030664107375089156096 :=
  by decide +kernel

private theorem block131 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,true,true] = -8161607149838238684386462707990149348365439143908679310513840618718636277760 :=
  by decide +kernel

theorem Reflected21.blockSum0Part10 :
    (flags10.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      1330897241683134925051564261665323933817133244097357145825685723045429248 := by
  simp only [flags10, List.map_cons, List.map_nil,
    block120, block121, block122, block123, block124, block125, block126, block127, block128, block129, block130, block131]
  decide +kernel
