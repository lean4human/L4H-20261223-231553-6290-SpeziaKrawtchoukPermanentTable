import Reflected21Data

open Reflected21

private theorem block456 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,false,false] = -575550811361587313381477927517233149544551865102885756335735332180497730109440 :=
  by decide +kernel

private theorem block457 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,false,true] = 580056491163340852689818434575697123877057035641271930399497600290593733345280 :=
  by decide +kernel

private theorem block458 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,true,false] = 545295446639896117960793753704077395551221153610953375022883812922871898963968 :=
  by decide +kernel

private theorem block459 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false,true,true] = -549809306725484031503025155995867293833563855543690498167913460622613278621696 :=
  by decide +kernel

private theorem block460 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,false,false] = 627000014422036173567518393460776547689443999965656269975091799517072849895424 :=
  by decide +kernel

private theorem block461 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,false,true] = -631518326720709636898930756864237731242823253778617248257711501929454581579776 :=
  by decide +kernel

private theorem block462 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,true,false] = -596612716144921973560033237399492313421891811615855247011947541014268178595840 :=
  by decide +kernel

private theorem block463 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true,true,true] = 601139116150632148587553409563120923322635656542623914717864686109092478976000 :=
  by decide +kernel

private theorem block464 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,false,false] = -852333656438612355575550658040718091606466665745901255983212860191451773927424 :=
  by decide +kernel

private theorem block465 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,false,true] = 856192146182530634484884826134858605897659019617132140899530808682919808204800 :=
  by decide +kernel

private theorem block466 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,true,false] = 823231153343037022597214925777578630460592704815322120340196977022077363027968 :=
  by decide +kernel

private theorem block467 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false,true,true] = -827099666727354406103578133088318673575951325148497090762437200812066058797056 :=
  by decide +kernel

theorem Reflected21.blockSum0Part38 :
    (flags38.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -10116217196767134812125689758026426639206742487345163892212205723469217792 := by
  simp only [flags38, List.map_cons, List.map_nil,
    block456, block457, block458, block459, block460, block461, block462, block463, block464, block465, block466, block467]
  decide +kernel
