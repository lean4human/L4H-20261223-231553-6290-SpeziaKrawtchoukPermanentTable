import Reflected17Data

open Reflected17

private theorem block32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false] = -272989321811582287261717282093505941566652416000 :=
  by decide +kernel

private theorem block33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true] = 271997477606315269865443110377924263582000742400 :=
  by decide +kernel

private theorem block34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false] = 274884199343344797908525469863242738976371507200 :=
  by decide +kernel

private theorem block35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true] = -273880056645998629744402958542432943991139860480 :=
  by decide +kernel

private theorem block36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false] = 267673447907404767225219560303218344812064276480 :=
  by decide +kernel

private theorem block37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true] = -266697150573779498192154805402635850238562140160 :=
  by decide +kernel

private theorem block38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false] = -269617418937647675899203741675759283487247433728 :=
  by decide +kernel

private theorem block39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true] = 268628974369425170895640558715814751491330146304 :=
  by decide +kernel

private theorem block40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false] = 200136879861746809291824239674277474945646723072 :=
  by decide +kernel

private theorem block41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true] = -199793098944154406203964543029385432330800201728 :=
  by decide +kernel

private theorem block42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false] = -201084849919491898536636079013256319918827110400 :=
  by decide +kernel

private theorem block43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true] = 200728202745847658529869962274547708949356871680 :=
  by decide +kernel

private theorem block44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false] = -198046354039958420556580053133946928820943585280 :=
  by decide +kernel

private theorem block45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true] = 197715879241409818527354563762658956179044040704 :=
  by decide +kernel

private theorem block46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false] = 199047363568814981836122687330267185068910837760 :=
  by decide +kernel

private theorem block47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true] = -198704171363211256595864731235992331190785802240 :=
  by decide +kernel

theorem Reflected17.blockSum1Part2 :
    (flags2.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      2408485201089475958175036392459766595584 := by
  simp only [flags2, List.map_cons, List.map_nil,
    block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47]
  decide +kernel
