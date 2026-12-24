import Reflected21Data

open Reflected21

private theorem block24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,false,false,false] = 3055383907561152352835686902253983231413973438414010520021785116672 :=
  by decide +kernel

private theorem block25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,false,false,true] = -2292748766705459374064940669834287333417874949426982993633319321600 :=
  by decide +kernel

private theorem block26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,false,true,false] = -3426466818833663755318243960150303052666240559605792481075045335040 :=
  by decide +kernel

private theorem block27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,false,true,true] = 2730743484537988802670974930227739850738152586258398209571291136000 :=
  by decide +kernel

private theorem block28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,true,false,false] = -2253791770406547412048617749123382904096825213084957707037600382976 :=
  by decide +kernel

private theorem block29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,true,false,true] = 1950769533917419388972272275295036928487417491825985219691756388352 :=
  by decide +kernel

private theorem block30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,true,true,false] = 2491823791839088859921874324601662949041898822783812411614092591104 :=
  by decide +kernel

private theorem block31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,true,true,true] = -2195402301841419187528189295501553780363410015315340335421157539840 :=
  by decide +kernel

private theorem block32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,false,false,false] = -1181755827659482655480868398863469803044439185613319785505091905126400 :=
  by decide +kernel

private theorem block33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,false,false,true] = 1131679449974449315790130431241792804992180696141399641125237219655680 :=
  by decide +kernel

private theorem block34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,false,true,false] = 1281413404128506595885385831723247697689450525852749743056362231824384 :=
  by decide +kernel

private theorem block35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,false,true,true] = -1228374379108890421968654732869094650797620846955035985062850147123200 :=
  by decide +kernel

theorem Reflected21.blockSum1Part2 :
    (flags2.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      3022958394651393901433947990244944728708281027642746457389201883136 := by
  simp only [flags2, List.map_cons, List.map_nil,
    block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35]
  decide +kernel
