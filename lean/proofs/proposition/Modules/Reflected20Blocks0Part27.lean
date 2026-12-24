import Reflected20Data

open Reflected20

private theorem block432 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,false,false] = 6039880945600336732759975010512948186737479175331651975554236619423744 :=
  by decide +kernel

private theorem block433 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,false,true] = -5999506290974011994778083937793393951578773049879075707607252090224640 :=
  by decide +kernel

private theorem block434 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,true,false] = -6204068245695700690361067296721301627991347611148505677274255594618880 :=
  by decide +kernel

private theorem block435 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false,true,true] = 6164045318009112424427751380816716004945803875383784739757010003689472 :=
  by decide +kernel

private theorem block436 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,false,false] = -5705308289034832259255790476317495084430531465845216274541924612833280 :=
  by decide +kernel

private theorem block437 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,false,true] = 5665130195906299148831940525080498419321753867859413894373436007907328 :=
  by decide +kernel

private theorem block438 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,true,false] = 5868508064906430733410164993622759410439819977686900412063510138191872 :=
  by decide +kernel

private theorem block439 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true,true,true] = -5828682234553899816640040423755833427091156084877338404974818368684032 :=
  by decide +kernel

private theorem block440 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,false,false] = -6486649142087609132837591116541085388542823347313756327944178473369600 :=
  by decide +kernel

private theorem block441 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,false,true] = 6445867496002506958380751404839229862922620317491335754886896412524544 :=
  by decide +kernel

private theorem block442 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,true,false] = 6653089496114046628169154987913721530932702756432449951253496388911104 :=
  by decide +kernel

private theorem block443 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false,true,true] = -6612659863780494404899697732164110112537847694920689546311556650762240 :=
  by decide +kernel

private theorem block444 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,false,false] = 6145057468809932023203379028754912799981309676623351620572209798447104 :=
  by decide +kernel

private theorem block445 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,false,true] = -6104468078714728858098424811220218742371764205874523120870812914024448 :=
  by decide +kernel

private theorem block446 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,true,false] = -6310516258022643601179113556862843469991695443116668881742536837693440 :=
  by decide +kernel

private theorem block447 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,true,true] = 6270279417281279982069707168692142819428689987245345192025685569306624 :=
  by decide +kernel

theorem Reflected20.blockSum0Part27 :
    (flags27.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -233976126796984851143352769825759268921540400780854603808768 := by
  simp only [flags27, List.map_cons, List.map_nil,
    block432, block433, block434, block435, block436, block437, block438, block439, block440, block441, block442, block443, block444, block445, block446, block447]
  decide +kernel
