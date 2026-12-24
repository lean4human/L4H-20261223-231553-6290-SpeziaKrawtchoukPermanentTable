import Reflected21Data

open Reflected21

private theorem block444 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,true,false,false] = -375201554761672307252821738285284408387624884844200830718648914359305612820480 :=
  by decide +kernel

private theorem block445 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,true,false,true] = 377788937481398677154500919490225476137978835549504849258842008916060633300992 :=
  by decide +kernel

private theorem block446 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,true,true,false] = 346671166554453632532554711212024383261898926916228165612327070946110520426496 :=
  by decide +kernel

private theorem block447 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,true,true,true] = -349237842297613345916667012508059172688649732258918564508922595869495710973952 :=
  by decide +kernel

private theorem block448 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,false,false,false] = 683197278812002892871709759202191811696087248024785099042702009038147892019200 :=
  by decide +kernel

private theorem block449 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,false,false,true] = -688109051673222098341869261363395128910702789151929121585797951715624290877440 :=
  by decide +kernel

private theorem block450 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,false,true,false] = -651640872269287567333757198694875068150799599754223848638405562466363525562368 :=
  by decide +kernel

private theorem block451 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,false,true,true] = 656559121774934611777106931296186971680872984610262036858763089940615415201792 :=
  by decide +kernel

private theorem block452 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,true,false,false] = -735853804638746474848528713571796313865211595816821045906877205753338945077248 :=
  by decide +kernel

private theorem block453 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,true,false,true] = 740780484077115699034366148305707368558996019698202690520780939944411235614720 :=
  by decide +kernel

private theorem block454 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,true,true,false] = 704163095168370023412413299546083045290493220766603634967825797940133719179264 :=
  by decide +kernel

private theorem block455 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,true,true,true] = -709096153999586839263134767514251678570153016490696269230476948353343238963200 :=
  by decide +kernel

theorem Reflected21.blockSum1Part37 :
    (flags37.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      20804228146903825873077114757286053185617248796795672111738208008091467776 := by
  simp only [flags37, List.map_cons, List.map_nil,
    block444, block445, block446, block447, block448, block449, block450, block451, block452, block453, block454, block455]
  decide +kernel
