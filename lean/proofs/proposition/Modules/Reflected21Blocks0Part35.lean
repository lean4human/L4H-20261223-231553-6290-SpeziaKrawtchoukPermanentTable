import Reflected21Data

open Reflected21

private theorem block420 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,false,false] = -106915057267826761948376590940509120725279465780290343369511927715102541742080 :=
  by decide +kernel

private theorem block421 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,false,true] = 109349750548812406891919250546483430249209241283296792460093002830877657399296 :=
  by decide +kernel

private theorem block422 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,true,false] = 80059909990300394710723428876074329614933921762400855034890026827846523027456 :=
  by decide +kernel

private theorem block423 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,true,true] = -82474852177359939689592431568325689902648943518564208878354401359520774225920 :=
  by decide +kernel

private theorem block424 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,false,false] = -58507192030023124523881826449014029894470973115163795532936853009478346342400 :=
  by decide +kernel

private theorem block425 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,false,true] = 60835912610273735454508919050121098135244264280483329146278505936408459345920 :=
  by decide +kernel

private theorem block426 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,true,false] = 31509959092793760751632253692171596596962210853884991503706385373007244689408 :=
  by decide +kernel

private theorem block427 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,true,true] = -33818825765855341054967247381210987031629840712296834474113645617422998175744 :=
  by decide +kernel

private theorem block428 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,false,false] = 98806551559016135819816600466113523811446884269929921570434217379913395077120 :=
  by decide +kernel

private theorem block429 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,false,true] = -101203487496714173071039213778426503056136585095434067257628946835550580506624 :=
  by decide +kernel

private theorem block430 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,true,false] = -71682754790934095307856743174597691281493392609188801649453732845760125337600 :=
  by decide +kernel

private theorem block431 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,true,true] = 74059757329147818052782966138121791542654710613219137898983409751993738067968 :=
  by decide +kernel

theorem Reflected21.blockSum0Part35 :
    (flags35.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      19671601630816085669365477001748058792032232276976452386040717211651276800 := by
  simp only [flags35, List.map_cons, List.map_nil,
    block420, block421, block422, block423, block424, block425, block426, block427, block428, block429, block430, block431]
  decide +kernel
