import Reflected21Data

open Reflected21

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,false,false] = 1429188316288561914707681382397106835566218994232271854108672 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,false,true] = 381511688691041549602276288049173556193483648479063021977600 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,true,false] = -3752133480655505007583819798681803354733431894194693943066624 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,true,true] = -8303252958166809204227428234704025223163042561589874226364416 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,false,false] = 7820701717898410671046021271613930772186742789698763934924800 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,false,true] = 957422963870006171084430970196735701263077947331504037351653376 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,true,false] = 298140476696332357228679361743325981957622570052653452519014400 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,true,true] = -347957175317199601309405198532865488732564158003432071251361792 :=
  by decide +kernel

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,false,false] = -43808264465962238165110477314112572080563630336709039563128963072 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,false,true] = 28103381961087358481050960107934032495623176944067270295886495744 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,true,false] = 20969795827490788172169861009899474694307010203940460476422422528 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,true,true] = -21142630583977952016901157737237641272528171658183867898842316800 :=
  by decide +kernel

theorem Reflected21.blockSum0Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -14972534980828848901863564069200835586087428516527825740401475584 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11]
  decide +kernel
