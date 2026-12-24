import Reflected21Data

open Reflected21

private theorem block360 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,false,false] = -1179981801223532607686243325757158088231960464220564191585993539072481004879872 :=
  by decide +kernel

private theorem block361 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,false,true] = 1194720396771092803926565901102732352457928070503519330932405708273633864974336 :=
  by decide +kernel

private theorem block362 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,true,false] = 1121647173634318895616252274316167755420911328477234496814424651162653042933760 :=
  by decide +kernel

private theorem block363 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false,true,true] = -1136375573152589221037820122516707040619839007727445713938042339754995917783040 :=
  by decide +kernel

private theorem block364 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,false,false] = 1280852821166265913559083241663511139464118404015631390085068460523366119374848 :=
  by decide +kernel

private theorem block365 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,false,true] = -1295604140972470192162349884929463903595643784014331473825475797574808506466304 :=
  by decide +kernel

private theorem block366 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,true,false] = -1222331043852363832966503404549886853152487873944412415058426555726864863723520 :=
  by decide +kernel

private theorem block367 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true,true,true] = 1237072067051634368386910667917062819850554448704208369218898711111334321192960 :=
  by decide +kernel

private theorem block368 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,false,false] = -1706066920249902565001739065297594430886668888654186736032264555713726433460224 :=
  by decide +kernel

private theorem block369 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,false,true] = 1719676327997236676252940056058794670986444479392871525119714517050016451788800 :=
  by decide +kernel

private theorem block370 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,true,false] = 1649241322338651093085130568009337408903764919413912107093834684041895237124096 :=
  by decide +kernel

private theorem block371 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,true,true] = -1662842873120874074747916758862029091919365460033692877871365877879168984678400 :=
  by decide +kernel

theorem Reflected21.blockSum0Part30 :
    (flags30.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      7756387467257224310147154766738677756171912743810952778066440853326397440 := by
  simp only [flags30, List.map_cons, List.map_nil,
    block360, block361, block362, block363, block364, block365, block366, block367, block368, block369, block370, block371]
  decide +kernel
