import Reflected21Data

open Reflected21

private theorem block156 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,true,false,false] = 6256138322436685940543753371857608196096374517266368942761944601754362445824 :=
  by decide +kernel

private theorem block157 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,true,false,true] = -5894530845199497682671062915270246413312180896367769103695766930932990214144 :=
  by decide +kernel

private theorem block158 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,true,true,false] = -6589238914483201531992617613701635753753407806695438953408692326379940741120 :=
  by decide +kernel

private theorem block159 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,true,true,true] = 6226318561282929856680766853237151398227289189856003899612619029217489715200 :=
  by decide +kernel

private theorem block160 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,false,false,false] = 17102939740566697110484819949231490087026207963433518148636539667839818137600 :=
  by decide +kernel

private theorem block161 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,false,false,true] = -16730459471775719802354931434515037500734153629321982306287281196540383723520 :=
  by decide +kernel

private theorem block162 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,false,true,false] = -17403012433223308113330690779638540159854868614832753654952780707014591381504 :=
  by decide +kernel

private theorem block163 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,false,true,true] = 17029125850428191177188117433547866874539126782154193190658453624872677408768 :=
  by decide +kernel

private theorem block164 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,true,false,false] = -15761933641132546086860624250055872779678233074151157011130673730059270881280 :=
  by decide +kernel

private theorem block165 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,true,false,true] = 15389404053934904351289353196627016172962786548096942290757861794024402190336 :=
  by decide +kernel

private theorem block166 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,true,true,false] = 16059633322248557650142948938369136037229837228043382545137603373121581088768 :=
  by decide +kernel

private theorem block167 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,true,true,true] = -15685698804928722596665893280361796673583866238403693915461718651311008776192 :=
  by decide +kernel

theorem Reflected21.blockSum1Part13 :
    (flags13.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -1314259845029727546060530672860514835088030922385927371891451407854731264 := by
  simp only [flags13, List.map_cons, List.map_nil,
    block156, block157, block158, block159, block160, block161, block162, block163, block164, block165, block166, block167]
  decide +kernel
