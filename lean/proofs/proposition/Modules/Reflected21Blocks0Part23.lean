import Reflected21Data

open Reflected21

private theorem block276 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,false,false] = 955356478103613405371949551325984895364734102551779369687419956596066192719872 :=
  by decide +kernel

private theorem block277 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,false,true] = -973290863152152712009762203487751779482373244039849889499924652907758360723456 :=
  by decide +kernel

private theorem block278 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,true,false] = -896091279304676510425238005381837907096420396130581334916218151508389260165120 :=
  by decide +kernel

private theorem block279 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true,true,true] = 913985442264199862028763260364606337674075261721345443899844081165866010411008 :=
  by decide +kernel

private theorem block280 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,false,false] = 690322597878993138459977838597497342733427544361118723889054639504565926363136 :=
  by decide +kernel

private theorem block281 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,false,true] = -708232973168421959090877044433019547476031361218553260171582697297048282071040 :=
  by decide +kernel

private theorem block282 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,true,false] = -631078323767225405650929129566349083917914060003799895185051094269528752783360 :=
  by decide +kernel

private theorem block283 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false,true,true] = 648948426994243935401823420488235361508712025262491592880341747914163028492288 :=
  by decide +kernel

private theorem block284 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,false,false] = -797339650223715506915886739442275903914250676516970505786901132310228548714496 :=
  by decide +kernel

private theorem block285 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,false,true] = 815304312382700145280617210002591893423136761726797229160963098964066845065216 :=
  by decide +kernel

private theorem block286 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,true,false] = 737896348867389383884305280561301650800241913237661031863151653014653108224000 :=
  by decide +kernel

private theorem block287 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true,true,true] = -755820647173714268171914554217558611595611424144326283614448353371778753495040 :=
  by decide +kernel

theorem Reflected21.blockSum0Part23 :
    (flags23.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -40130298766491837171115188575351978273553192887777793350904505350846676992 := by
  simp only [flags23, List.map_cons, List.map_nil,
    block276, block277, block278, block279, block280, block281, block282, block283, block284, block285, block286, block287]
  decide +kernel
