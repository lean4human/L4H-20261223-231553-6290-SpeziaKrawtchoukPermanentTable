import Reflected21Data

open Reflected21

private theorem block372 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,true,false,false] = 1918590426571249758846396250556664088852320265193488959358677019704297982525440 :=
  by decide +kernel

private theorem block373 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,true,false,true] = -1932986847138331361298162105658300525203207972497465350072182869276017249222656 :=
  by decide +kernel

private theorem block374 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,true,true,false] = -1859490340273223297807333671138624712608639485368789816683932286038239524945920 :=
  by decide +kernel

private theorem block375 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,true,true,true] = 1873876751184796594409357377457799147075600048186207710789467542323183524773888 :=
  by decide +kernel

private theorem block376 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,false,false,false] = 1684197375114897219902454064527182305798775829143441323935258102864637058875392 :=
  by decide +kernel

private theorem block377 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,false,false,true] = -1698683212530523553639806787109394856275598196127484450293923205582502127206400 :=
  by decide +kernel

private theorem block378 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,false,true,false] = -1625159690413757255120779880562489591973308656177749267207277859332370412339200 :=
  by decide +kernel

private theorem block379 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,false,true,true] = 1639635517795363833881052681513133299312134719329436932713950585325961068150784 :=
  by decide +kernel

private theorem block380 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,true,false,false] = -1783329772794338953915849520237043602047824547636445952350038952601394310283264 :=
  by decide +kernel

private theorem block381 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,true,false,true] = 1797829193456393631455882433153363250458035957539267975155112141675664139878400 :=
  by decide +kernel

private theorem block382 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,true,true,false] = 1724101564379626776570397238457766399968551325814040822569142188096806904135680 :=
  by decide +kernel

private theorem block383 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,true,true,true] = -1738590868006034765004847360306961228784539358247534739293630635589974280372224 :=
  by decide +kernel

theorem Reflected21.blockSum1Part31 :
    (flags31.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -9902653881371721239279346906025427700070849585851379378228429947226030080 := by
  simp only [flags31, List.map_cons, List.map_nil,
    block372, block373, block374, block375, block376, block377, block378, block379, block380, block381, block382, block383]
  decide +kernel
