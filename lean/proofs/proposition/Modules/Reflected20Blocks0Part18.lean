import Reflected20Data

open Reflected20

private theorem block288 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,false,false] = 13809680249594993346757111939333011041725926609957639632113393414963200 :=
  by decide +kernel

private theorem block289 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,false,true] = -13719700721270807099132876765538623209497731046795054272493675840798720 :=
  by decide +kernel

private theorem block290 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,true,false] = -14076686081215132177150727342673720518044571437766637408016804865900544 :=
  by decide +kernel

private theorem block291 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,true,true] = 13987018207527325544402864096276344772702878932989684574839479939891200 :=
  by decide +kernel

private theorem block292 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,false,false] = -13208266870594470235241368566887054220985280798805611450847956136099840 :=
  by decide +kernel

private theorem block293 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,false,true] = 13118458462362277197526932647348532864885791962855046704155344265805824 :=
  by decide +kernel

private theorem block294 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,true,false] = 13474354025961322318727204541874867427290743333188901626623779259023360 :=
  by decide +kernel

private theorem block295 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,true,true] = -13384857911171473324980486130181139414690354067766402058274119748681728 :=
  by decide +kernel

private theorem block296 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,false,false] = -14600872779147367234891256135106445007690544618779127558172285933191168 :=
  by decide +kernel

private theorem block297 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,false,true] = 14510959251252956535509003632789216031957425237211898388089798697943040 :=
  by decide +kernel

private theorem block298 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,true,false] = 14869421552768640399365655841135761142387652659290142862635985031659520 :=
  by decide +kernel

private theorem block299 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,true,true] = -14779820131498369077782767784628420829966673807154107409072001583677440 :=
  by decide +kernel

private theorem block300 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,false,false] = 13993267752990621446035183258016529726117328169990728605113273769000960 :=
  by decide +kernel

private theorem block301 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,false,true] = -13903521045710502427825480819110184217260373823514913946534056678129664 :=
  by decide +kernel

private theorem block302 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,true,false] = -14260903489719619544724171525796444390098898555116851747819912542814208 :=
  by decide +kernel

private theorem block303 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,true,true] = 14171469527589295803713842727936295681957093306527463468417816597626880 :=
  by decide +kernel

theorem Reflected20.blockSum0Part18 :
    (flags18.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -280308529691336385211473119209587943687199989241942353379328 := by
  simp only [flags18, List.map_cons, List.map_nil,
    block288, block289, block290, block291, block292, block293, block294, block295, block296, block297, block298, block299, block300, block301, block302, block303]
  decide +kernel
