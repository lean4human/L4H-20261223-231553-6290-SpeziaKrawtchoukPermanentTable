import Reflected21Data

open Reflected21

private theorem block492 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,true,false,false] = -674878981070678678595893517611408286517301001420033249383159975190657465581568 :=
  by decide +kernel

private theorem block493 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,true,false,true] = 679375825813287255313258899658251395967527487020213643162206901695110705053696 :=
  by decide +kernel

private theorem block494 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,true,true,false] = 643092676291401712252757612689103767943208981089647681760866443011398041600000 :=
  by decide +kernel

private theorem block495 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,true,true,true] = -647596428043815346341570901791464162572215731962192198638318343724902215843840 :=
  by decide +kernel

private theorem block496 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,false,false,false] = 896720178224776907225483320995317905485444980561849381033156386526166043852800 :=
  by decide +kernel

private theorem block497 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,false,false,true] = -900594655068254143158990263999692478509097807783907603414789279277306890682368 :=
  by decide +kernel

private theorem block498 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,false,true,false] = -866268998725652971259157789537589213393332595136957570666683874517684961935360 :=
  by decide +kernel

private theorem block499 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,false,true,true] = 870152335808924959721007287974531532386876251727477177585007519452561932288000 :=
  by decide +kernel

private theorem block500 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,true,false,false] = -945497907555983592737460902815316707210613768676523314480480336192577776648192 :=
  by decide +kernel

private theorem block501 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,true,false,true] = 949386347848126435111721499020884256677439790592055870314493711537046785359872 :=
  by decide +kernel

private theorem block502 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,true,true,false] = 914922789958980846688526576350215052290489406278814115421438294723000816107520 :=
  by decide +kernel

private theorem block503 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,true,true,true] = -918819996144392287494284490804373207000858368228923962825276105052239807119360 :=
  by decide +kernel

theorem Reflected21.blockSum1Part41 :
    (flags41.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -6812663278903274602669871540144452432375938480030131538657010084793548800 := by
  simp only [flags41, List.map_cons, List.map_nil,
    block492, block493, block494, block495, block496, block497, block498, block499, block500, block501, block502, block503]
  decide +kernel
