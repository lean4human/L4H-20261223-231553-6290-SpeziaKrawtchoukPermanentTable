import Reflected21Data

open Reflected21

private theorem block312 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,false,false] = -378925873165124100066847699396641226104204639683026849342726500118613238743040 :=
  by decide +kernel

private theorem block313 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,false,true] = 395143326086362510223605190118174627492842983727423193661579880286296922390528 :=
  by decide +kernel

private theorem block314 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,true,false] = 320871504905715414322529766598110897418298548636515426743389301895956539637760 :=
  by decide +kernel

private theorem block315 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false,true,true] = -337049097518457278448693713759541163176517505602168970367178400439019560239104 :=
  by decide +kernel

private theorem block316 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,false,false] = 480020573505761454709500432211209979206912137153753794455283211149325082034176 :=
  by decide +kernel

private theorem block317 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,false,true] = -496296696613079216409063422446902006394288035644258803459355863822170209648640 :=
  by decide +kernel

private theorem block318 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,true,false] = -421776179044042680864089739593570958264602741621186712880062948687600251043840 :=
  by decide +kernel

private theorem block319 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true,true,true] = 438012354264495960489483077680691082149391657280889764947775680355442419040256 :=
  by decide +kernel

private theorem block320 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,false,false] = -1656118507701684806431671725431214478335586719269879910647084688104927952633856 :=
  by decide +kernel

private theorem block321 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,false,true] = 1671709284004073045332968202517144562936614907390111017303508807908437650309120 :=
  by decide +kernel

private theorem block322 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,true,false] = 1596908966896530870459983261839233245497072207263939445286995388893380539842560 :=
  by decide +kernel

private theorem block323 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,true,true] = -1612488750829434784394271183090571156585281049247303928127460744727305165733888 :=
  by decide +kernel

theorem Reflected21.blockSum0Part26 :
    (flags26.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      10904791116388923432447246123405840651750384807467574663124589202775212032 := by
  simp only [flags26, List.map_cons, List.map_nil,
    block312, block313, block314, block315, block316, block317, block318, block319, block320, block321, block322, block323]
  decide +kernel
