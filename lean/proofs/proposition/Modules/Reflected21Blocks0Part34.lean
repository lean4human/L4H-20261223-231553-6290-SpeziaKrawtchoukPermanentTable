import Reflected21Data

open Reflected21

private theorem block408 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,false,false] = -148507256189821839688646815956285430102527189763631442416690505658072521768960 :=
  by decide +kernel

private theorem block409 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,false,true] = 151639734554770684506025122415915100943818330674624883235579457615299474358272 :=
  by decide +kernel

private theorem block410 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,true,false] = 121326743615095786452061207588809299999845986290043413937802155454629937152000 :=
  by decide +kernel

private theorem block411 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false,true,true] = -124440901114624012352867366320817519893236795574210071326488351141304532467712 :=
  by decide +kernel

private theorem block412 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,false,false] = 190097288768227601027905537974484724557157784407887712249041969347564121620480 :=
  by decide +kernel

private theorem block413 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,false,true] = -193292644083763348866190196594767397410868282208509028116380334187744967262208 :=
  by decide +kernel

private theorem block414 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,true,false] = -162789326844491365027953529064012218085819326202484505142279194605068513968128 :=
  by decide +kernel

private theorem block415 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true,true,true] = 165966278753060701395749994068293984045567534320660837489414149933732871536640 :=
  by decide +kernel

private theorem block416 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,false,false] = 66448711883882954836494913189659088144701588518360496805122996108441094717440 :=
  by decide +kernel

private theorem block417 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,false,true] = -68815691750936596406724701314387255396454370530829839473837256753776070492160 :=
  by decide +kernel

private theorem block418 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,true,false] = -39719934300637327621039016571392797796778979378292948264006192522884716429312 :=
  by decide +kernel

private theorem block419 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,true,true] = 42067242587191193636712049217395654627818817915185677525836078679182201061376 :=
  by decide +kernel

theorem Reflected21.blockSum0Part34 :
    (flags34.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -19754122045568108472801367104766366774901531194813496885027730001621942272 := by
  simp only [flags34, List.map_cons, List.map_nil,
    block408, block409, block410, block411, block412, block413, block414, block415, block416, block417, block418, block419]
  decide +kernel
