import Reflected21Data

open Reflected21

private theorem block168 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,false,false,false] = -20943700915941642343823959356971828368316086363483087185520910192381024796672 :=
  by decide +kernel

private theorem block169 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,false,false,true] = 20563964040628266734469048959488852016955301508569003622307009923478171156480 :=
  by decide +kernel

private theorem block170 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,false,true,false] = 21230159411456745650788895787496029032025032827959107436745323781051278950400 :=
  by decide +kernel

private theorem block171 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,false,true,true] = -20849025721162633061591699572199094113317084716027856188255738622203081523200 :=
  by decide +kernel

private theorem block172 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,true,false,false] = 19584967617556192565164502705069201008329001709984668354305963939432927068160 :=
  by decide +kernel

private theorem block173 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,true,false,true] = -19205179955554037085841477631454164298143386256362042317581936446219153833984 :=
  by decide +kernel

private theorem block174 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,true,true,false] = -19869096552583052056755556763623102532457860143857600996283246202334688051200 :=
  by decide +kernel

private theorem block175 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,true,true,true] = 19487913455315132462197029772419595250092939000376787213691974905109927690240 :=
  by decide +kernel

private theorem block176 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,false,false,false] = -13459435933994460655140781446525350173169863693142549683044320141425099407360 :=
  by decide +kernel

private theorem block177 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,false,false,true] = 13090204025916224797336817241397109929236245317755626357311500230756558438400 :=
  by decide +kernel

private theorem block178 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,false,true,false] = 13718115325095201138186918659448633598287072095939373337718563110852155670528 :=
  by decide +kernel

private theorem block179 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,false,true,true] = -13347519407523879550144882732420218958755541601050678851204565290348082888704 :=
  by decide +kernel

theorem Reflected21.blockSum1Part14 :
    (flags14.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      1365389208058594844855622125662390765769686660751100189618995769888473088 := by
  simp only [flags14, List.map_cons, List.map_nil,
    block168, block169, block170, block171, block172, block173, block174, block175, block176, block177, block178, block179]
  decide +kernel
