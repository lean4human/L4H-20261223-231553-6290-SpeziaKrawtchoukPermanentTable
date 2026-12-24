import Reflected21Data

open Reflected21

private theorem block336 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,false,false] = 2037234861732887398506531334782405681404502827490320150037873526056210803982336 :=
  by decide +kernel

private theorem block337 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,false,true] = -2051722371244053136570796651284516471052393186359216050353480278819850340532224 :=
  by decide +kernel

private theorem block338 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,true,false] = -1979422832526599689253962624457778966239459164542674754501467040772358406144000 :=
  by decide +kernel

private theorem block339 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,true,true] = 1993901582754998511800115507533889650501023778382707846698584739641793550745600 :=
  by decide +kernel

private theorem block340 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,false,false] = -2137907128542995503997577807321312575808048480972310642146314070680945452646400 :=
  by decide +kernel

private theorem block341 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,false,true] = 2152401393179545830504025858389179960365260276764517866394895952979605720137728 :=
  by decide +kernel

private theorem block342 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,true,false] = 2079897975257738516280120552157071957029118251800472620468329543445575861534720 :=
  by decide +kernel

private theorem block343 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,true,true] = -2094383374972720539293277809826503576786915303884541064747893468262103473192960 :=
  by decide +kernel

private theorem block344 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,false,false] = -1890312933525882309779171649386745946796720217659486425172108127060278101671936 :=
  by decide +kernel

private theorem block345 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,false,true] = 1904911414627092042012775693915339347039236063767507802433717140158634243653632 :=
  by decide +kernel

private theorem block346 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,true,false] = 1832420031723923739240443064571109410580779052653750042211954653152523132600320 :=
  by decide +kernel

private theorem block347 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,true,true] = -1847009658939312130449701102486621956582373051812442890979919428399161178849280 :=
  by decide +kernel

theorem Reflected21.blockSum0Part28 :
    (flags28.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      8959524622728999524366585516513654010845628604500344173141439646359617536 := by
  simp only [flags28, List.map_cons, List.map_nil,
    block336, block337, block338, block339, block340, block341, block342, block343, block344, block345, block346, block347]
  decide +kernel
