import Reflected20Data

open Reflected20

private theorem block384 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,false,false] = 6779866541589030149606760957146191414092332578095787477635917728972800 :=
  by decide +kernel

private theorem block385 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,false,true] = -6744722791242389032314661957593180329250062181081110552230395222425600 :=
  by decide +kernel

private theorem block386 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,true,false] = -6926475688577599615359576250629656605532665183356399775075381788278784 :=
  by decide +kernel

private theorem block387 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false,true,true] = 6891663971961410809410077534654773681495500905689594675916123720908800 :=
  by decide +kernel

private theorem block388 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,false,false] = -6452636809199874686428022558037061121057928065716912140691837739335680 :=
  by decide +kernel

private theorem block389 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,false,true] = 6417672878719421894035135315760623701420940920496537851335707820294144 :=
  by decide +kernel

private theorem block390 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,true,false] = 6598239563843802518826278190228102190861381190524346211339396867686400 :=
  by decide +kernel

private theorem block391 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true,true,true] = -6563608201242937097269377335997079399513960608082171978477050651475968 :=
  by decide +kernel

private theorem block392 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,false,false] = -7224292406079501368400042673831665110078420501685588338861915397685248 :=
  by decide +kernel

private theorem block393 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,false,true] = 7188837262564761091073119301513220188570824538766543951098663330119680 :=
  by decide +kernel

private theorem block394 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,true,false] = 7373219779515724662290125166112102521024119069868253785055065674874880 :=
  by decide +kernel

private theorem block395 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false,true,true] = -7338096973390832175083377702902715503769792320961684514172890479853568 :=
  by decide +kernel

private theorem block396 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,false,false] = 6890586717979869685427975126057421392169069733633732443333657687490560 :=
  by decide +kernel

private theorem block397 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,false,true] = -6855307125272884903061840278759258389684653097613457477234318559412224 :=
  by decide +kernel

private theorem block398 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,true,false] = -7038513672345320974482695776590914723396266601168407252034427562229760 :=
  by decide +kernel

private theorem block399 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,true,true] = 7003566950909531818427457732146953937854897734820497388794937973145600 :=
  by decide +kernel

theorem Reflected20.blockSum0Part24 :
    (flags24.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -267787223302665210722142154794681887770438244268746597203968 := by
  simp only [flags24, List.map_cons, List.map_nil,
    block384, block385, block386, block387, block388, block389, block390, block391, block392, block393, block394, block395, block396, block397, block398, block399]
  decide +kernel
