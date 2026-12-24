import Reflected21Data

open Reflected21

private theorem block432 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,false,false,false] = -344121834962295166956657556780730237265999199649742777682971281936877499711488 :=
  by decide +kernel

private theorem block433 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,false,false,true] = 346674163591494818650770897095376170625442220183090779186844978180803774119936 :=
  by decide +kernel

private theorem block434 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,false,true,false] = 315983974862052462764036388233154930993084061843180189876901843227391589089280 :=
  by decide +kernel

private theorem block435 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,false,true,true] = -318515858992833538151405440182245379804270926366504191613967951908158549524480 :=
  by decide +kernel

private theorem block436 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,true,false,false] = 384369313565082413967727524813056724537372614928717761390680734488597165506560 :=
  by decide +kernel

private theorem block437 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,true,false,true] = -386989228784167842243883492756118879840156988761900265597577564226314680926208 :=
  by decide +kernel

private theorem block438 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,true,true,false] = -356109332865978857213678561896971439382141640440069284505684031549599033327616 :=
  by decide +kernel

private theorem block439 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,true,true,true] = 358708719379259246976538544528200623502115016366178023365199237669128597667840 :=
  by decide +kernel

private theorem block440 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,false,false,false] = 335130923883429188467734297483652085382354146734534830215668278761475708813312 :=
  by decide +kernel

private theorem block441 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,false,false,true] = -337650220983511390193891973536531994841486118841107268188100355795646385487872 :=
  by decide +kernel

private theorem block442 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,false,true,false] = -306722876684479859141958179864099116017224968464036476431324448124871857143808 :=
  by decide +kernel

private theorem block443 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,false,true,true] = 309221550991211727280754185368923038434085905506134670938101431634884332355584 :=
  by decide +kernel

theorem Reflected21.blockSum1Part36 :
    (flags36.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -20707000736795793913367494333473676825876961524009046229129579186838568960 := by
  simp only [flags36, List.map_cons, List.map_nil,
    block432, block433, block434, block435, block436, block437, block438, block439, block440, block441, block442, block443]
  decide +kernel
