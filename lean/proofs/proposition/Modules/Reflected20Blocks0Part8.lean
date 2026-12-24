import Reflected20Data

open Reflected20

private theorem block128 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,false,false] = -34152251447149128852790491939526174397140515864559438172234396467200 :=
  by decide +kernel

private theorem block129 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,false,true] = 33507357619868416245772309071555184590364919983535387404167806976000 :=
  by decide +kernel

private theorem block130 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,true,false] = 36950623205111918951577730399721216324191929492118272108436389888000 :=
  by decide +kernel

private theorem block131 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false,true,true] = -36303302097340759725961898675821138883136170557075231036482433056768 :=
  by decide +kernel

private theorem block132 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,false,false] = 33960052189704300832270250674190380775760975825257023015211803607040 :=
  by decide +kernel

private theorem block133 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,false,true] = -33301681428267948293394402788697607769423908085314159908239704064000 :=
  by decide +kernel

private theorem block134 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,true,false] = -36758806227036365485348051044589915623643585809432525453707251286016 :=
  by decide +kernel

private theorem block135 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,true,true] = 36098007503667260421871707369550139937898184247407729703806935498752 :=
  by decide +kernel

private theorem block136 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,false,false] = 42694637002545811829559491717956873253376153297627530868116548485120 :=
  by decide +kernel

private theorem block137 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,false,true] = -42019906807035170506487187038610270772212224977469358233674265395200 :=
  by decide +kernel

private theorem block138 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,true,false] = -45520765323231948054722579576688881596745112727516066619813422694400 :=
  by decide +kernel

private theorem block139 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,true,true] = 44843635475406998194011483643603552305259575982447670819074558918656 :=
  by decide +kernel

private theorem block140 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,false,false] = -42464911385315192408450270676097610042138372894037918546131800817664 :=
  by decide +kernel

private theorem block141 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,false,true] = 41776719280219831206521985145101580454427810790877918284599747674112 :=
  by decide +kernel

private theorem block142 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,true,false] = 45291270672905089097233847031852799958417150451859081093698985918464 :=
  by decide +kernel

private theorem block143 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,true,true] = -44600678403454842935989875572587241822585755585509686069499745271808 :=
  by decide +kernel

theorem Reflected20.blockSum0Part8 :
    (flags8.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -169401729484325952259087113307328946429783770742670242086912 := by
  simp only [flags8, List.map_cons, List.map_nil,
    block128, block129, block130, block131, block132, block133, block134, block135, block136, block137, block138, block139, block140, block141, block142, block143]
  decide +kernel
