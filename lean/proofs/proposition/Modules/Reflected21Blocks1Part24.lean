import Reflected21Data

open Reflected21

private theorem block288 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,false,false,false] = -160287796973965136407316941030619459586602104721009280403677418514731740692480 :=
  by decide +kernel

private theorem block289 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,false,false,true] = 177953338161590242875749005881835573583948208452990695349731999762963287244800 :=
  by decide +kernel

private theorem block290 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,false,true,false] = 100143807002086219593992626547875935728852874297285435892054279767331543449600 :=
  by decide +kernel

private theorem block291 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,false,true,true] = -117764198684479991149761321826031699770000570160936631063860341073677199081472 :=
  by decide +kernel

private theorem block292 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,true,false,false] = 265423088696625304611863112915194644616892442635156046563775723040042983096320 :=
  by decide +kernel

private theorem block293 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,true,false,true] = -283153325900999785143595364411459823122999501259316196087287661187169674854400 :=
  by decide +kernel

private theorem block294 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,true,true,false] = -205084927393693129259615225904647993486233266114476187258611539202377619865600 :=
  by decide +kernel

private theorem block295 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,true,true,true] = 222769922155492243613465893403040584898309616051086648326642421852359966588928 :=
  by decide +kernel

private theorem block296 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,false,false,false] = 23533205858439405106038678572273199868134791282123208728192349495072078692352 :=
  by decide +kernel

private theorem block297 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,false,false,true] = -41210914355846040995963422595149060314796307774158654919623657214201089228800 :=
  by decide +kernel

private theorem block298 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,false,true,false] = 36840935265054234933923109103008610915389453337371977482382983914847098372096 :=
  by decide +kernel

private theorem block299 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,false,true,true] = -19208528778113944690836654799850840488101757415686570546579082774231843340288 :=
  by decide +kernel

theorem Reflected21.blockSum1Part24 :
    (flags24.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -45394947810376912056504144530327157206121389569507936859942133772209618944 := by
  simp only [flags24, List.map_cons, List.map_nil,
    block288, block289, block290, block291, block292, block293, block294, block295, block296, block297, block298, block299]
  decide +kernel
