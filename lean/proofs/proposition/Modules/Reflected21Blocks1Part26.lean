import Reflected21Data

open Reflected21

private theorem block312 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,false,false,false] = -464859952566507995655834931280118503165722079671677674227917931616880096706560 :=
  by decide +kernel

private theorem block313 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,false,false,true] = 481844680578087511918919000919779402418561799510899208673058948319118647885824 :=
  by decide +kernel

private theorem block314 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,false,true,false] = 404671031743115958158356827830847205404514654154677725762905479663371839078400 :=
  by decide +kernel

private theorem block315 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,false,true,true] = -421612969153358053752608030281905012815180913792082865626967281240750686208000 :=
  by decide +kernel

private theorem block316 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,true,false,false] = 567939840517626275182581892023800276088806805201639397564060918740570058260480 :=
  by decide +kernel

private theorem block317 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,true,false,true] = -584986639913833353908875860065549003289414914848583954220336739951408274472960 :=
  by decide +kernel

private theorem block318 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,true,true,false] = -507559195009083915375535896924259659515506648343544011514176992694370614378496 :=
  by decide +kernel

private theorem block319 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,true,true,true] = 524563110400309759948580821165946489007448210076494314684309360866562259550208 :=
  by decide +kernel

private theorem block320 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,false,false,false] = -1770809074327162373801025248987273086791053508929005920774236497722788548706304 :=
  by decide +kernel

private theorem block321 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,false,false,true] = 1787205530371878348824516378690634913189292203180662109652837249469955128164352 :=
  by decide +kernel

private theorem block322 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,false,true,false] = 1709481807546071292126313187584933367450529654318557805648087216817916451225600 :=
  by decide +kernel

private theorem block323 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,false,true,true] = -1725865235483862470794834096780098035131355499353606873532963333316156286042112 :=
  by decide +kernel

theorem Reflected21.blockSum1Part26 :
    (flags26.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      12934703280982870554043896738352850919761504429262088660397335139877650432 := by
  simp only [flags26, List.map_cons, List.map_nil,
    block312, block313, block314, block315, block316, block317, block318, block319, block320, block321, block322, block323]
  decide +kernel
