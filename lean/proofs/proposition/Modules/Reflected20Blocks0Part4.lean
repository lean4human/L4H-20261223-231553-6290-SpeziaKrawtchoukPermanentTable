import Reflected20Data

open Reflected20

private theorem block64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,false,false] = -23775331565835141886990679552374591094562323497874630000622174208 :=
  by decide +kernel

private theorem block65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,false,true] = 23777893248263053232135711278990218414632580065948827371863801856 :=
  by decide +kernel

private theorem block66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,true,false] = 24351223332643287198194626705453562210680440683527692816218062848 :=
  by decide +kernel

private theorem block67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,true,true] = -24358394954318393826054671725129448099124828437138966418875744256 :=
  by decide +kernel

private theorem block68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,false,false] = 26334944954118137454763302641903973232541721337543527366798606336 :=
  by decide +kernel

private theorem block69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,false,true] = -26312281489075962200104603487794166904287958102894203030741188608 :=
  by decide +kernel

private theorem block70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,true,false] = -26957485451560473248054529692567663058650304971921972342235856896 :=
  by decide +kernel

private theorem block71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,true,true] = 26939337851080161381411986817284639536214589747687283454191337472 :=
  by decide +kernel

private theorem block72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,false,false] = 30048499458744215497587595251611113326064347322835476191847120896 :=
  by decide +kernel

private theorem block73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,false,true] = -30039659027325164024447937373392857906218308700975554839848157184 :=
  by decide +kernel

private theorem block74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,true,false] = -30664497649787126401080657753253111957462983248498270785316585472 :=
  by decide +kernel

private theorem block75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,true,true] = 30660153216217132024856160006123597143769878827576323042736865280 :=
  by decide +kernel

private theorem block76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,false,false] = -32603015250974163276319909174450046406361026605674324144416620544 :=
  by decide +kernel

private theorem block77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,false,true] = 32568489718595442483258060415356380711452043636919119771036811264 :=
  by decide +kernel

private theorem block78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,true,false] = 33265110570604015646963143277394350716555632373129442183211909120 :=
  by decide +kernel

private theorem block79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,true,true] = -33234996446873728170103863148652540092593287444614254115298476032 :=
  by decide +kernel

theorem Reflected20.blockSum0Part4 :
    (flags4.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -9485484708113986265513496590227349787014424483479450288128 := by
  simp only [flags4, List.map_cons, List.map_nil,
    block64, block65, block66, block67, block68, block69, block70, block71, block72, block73, block74, block75, block76, block77, block78, block79]
  decide +kernel
