import Reflected21Data

open Reflected21

private theorem block204 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,true,false,false] = 1433586600706637332446879700908101651995355506659120386027723570969170673664 :=
  by decide +kernel

private theorem block205 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,true,false,true] = -1278833863581251349465440288487027396799279232362734626701289461419306123264 :=
  by decide +kernel

private theorem block206 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,true,true,false] = -1463988158465948026553656547619576860867473039627250697358566695386472251392 :=
  by decide +kernel

private theorem block207 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,true,true,true] = 1308629556364498323017293682056030410434251966357513920024691289441383219200 :=
  by decide +kernel

private theorem block208 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,false,false,false] = -621208102308475469715024556508472872456036036285267333899952302664743649280 :=
  by decide +kernel

private theorem block209 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,false,false,true] = 468532910943709757886544439932478487579473100331218754914696409794037678080 :=
  by decide +kernel

private theorem block210 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,false,true,false] = 634476409852436947883103032266307104109613686652189198183916699681655095296 :=
  by decide +kernel

private theorem block211 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,false,true,true] = -481211217173889970945210020869815113486158587716591542052285235823382626304 :=
  by decide +kernel

private theorem block212 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,true,false,false] = 351317905489976455373296584108615148236143025659755194038557598154240294912 :=
  by decide +kernel

private theorem block213 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,true,false,true] = -198222015628033872499844422479163213588015726555503633346395136795713994752 :=
  by decide +kernel

private theorem block214 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,true,true,false] = -363545274297684821425761116413712789062236006705391228478898207068384133120 :=
  by decide +kernel

private theorem block215 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,true,true,true] = 209860344782256035310987002561900264264185417834200379302612791649154105344 :=
  by decide +kernel

theorem Reflected21.blockSum1Part17 :
    (flags17.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -604903315768658686832510544335179640175925758741229345188679468361711616 := by
  simp only [flags17, List.map_cons, List.map_nil,
    block204, block205, block206, block207, block208, block209, block210, block211, block212, block213, block214, block215]
  decide +kernel
