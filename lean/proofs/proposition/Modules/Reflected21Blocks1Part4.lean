import Reflected21Data

open Reflected21

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,false,false,false] = 479551701633859664818076297043844175752788991591492078983825693081600 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,false,false,true] = -493783248281401056636295675335313125843853164780873653810265480757248 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,false,true,false] = -449381722146286286493175931407790362621341927792563101659616090521600 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,false,true,true] = 462046881922014671297391549605475661062896905994154209911798832824320 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,true,false,false] = -350408084565729633389483097981534495208663694862846741705873382440960 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,true,false,true] = 350388556284723458580793006855023538464947983680853960934132023296000 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,true,true,false] = 327512505751996626762434639911649006858078514040764992444325999673344 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,true,true,true] = -326941519514751252254027647700021251058340083259370956600439335813120 :=
  by decide +kernel

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,false,false,false] = -229437744402411426488193507376115716511392253116331517686584065392640 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,false,false,true] = 262923015337667649187753480500670222979534033961192780763676333309952 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,false,true,false] = 206579240463183368342955905263558212395930278835449838558047213977600 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,false,true,true] = -237667436320340745691842443210713081253567287356659676190674266357760 :=
  by decide +kernel

theorem Reflected21.blockSum1Part4 :
    (flags4.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      1382146162525038036386576168732785017018296935262213942353474879488 := by
  simp only [flags4, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59]
  decide +kernel
