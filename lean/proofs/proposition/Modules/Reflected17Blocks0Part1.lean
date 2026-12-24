import Reflected17Data

open Reflected17

private theorem block16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false] = 14073024857284174369871194929594230526443520000 :=
  by decide +kernel

private theorem block17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true] = -14237661304098590004378759348688032337441587200 :=
  by decide +kernel

private theorem block18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false] = -14046095978384429862912268831784806993090314240 :=
  by decide +kernel

private theorem block19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true] = 14205576695184971670712254116460234486839246848 :=
  by decide +kernel

private theorem block20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false] = -12947693014103890405829742386516643641649266688 :=
  by decide +kernel

private theorem block21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true] = 13133182220074951151070315475171013226326392832 :=
  by decide +kernel

private theorem block22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false] = 12902550569441203928080295670901966629110808576 :=
  by decide +kernel

private theorem block23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true] = -13082720770618605251530234924232552195714711552 :=
  by decide +kernel

private theorem block24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false] = -8490988605622263225402733791023736045717946368 :=
  by decide +kernel

private theorem block25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true] = 8627599796663000613716330331083676405014200320 :=
  by decide +kernel

private theorem block26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false] = 8525772974239861527277694091350717620027392000 :=
  by decide +kernel

private theorem block27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true] = -8658238814361316978049719787673194149749719040 :=
  by decide +kernel

private theorem block28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false] = 7337966652980776768468980057587227837555802112 :=
  by decide +kernel

private theorem block29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true] = -7490518383921017712725878071961410500875517952 :=
  by decide +kernel

private theorem block30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false] = -7355969058931092377094443707046666701394411520 :=
  by decide +kernel

private theorem block31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true] = 7504237728757866511780514292181102190741422080 :=
  by decide +kernel

theorem Reflected17.blockSum0Part1 :
    (flags1.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      25564585600723053798115403126356425310208 := by
  simp only [flags1, List.map_cons, List.map_nil,
    block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31]
  decide +kernel
