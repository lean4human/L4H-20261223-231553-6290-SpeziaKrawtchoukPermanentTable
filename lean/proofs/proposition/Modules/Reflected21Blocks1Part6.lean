import Reflected21Data

open Reflected21

private theorem block72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,false,false,false] = -194962663049547893289764008945128140603057669519702488821438052556603392 :=
  by decide +kernel

private theorem block73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,false,false,true] = 199628753789423543820367909560213383605288970790443507583789114744373248 :=
  by decide +kernel

private theorem block74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,false,true,false] = 46870794235241323142599423380285720704993351007783186633429339026227200 :=
  by decide +kernel

private theorem block75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,false,true,true] = -50403234498999731203890288805527547126125238390899828761894975698894848 :=
  by decide +kernel

private theorem block76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,true,false,false] = 610504350940377654519093769149985598991456409737729258275073857018658816 :=
  by decide +kernel

private theorem block77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,true,false,true] = -614467418099776024836637350286276533812521077211669604043694697531572224 :=
  by decide +kernel

private theorem block78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,true,true,false] = -457502951308404651023359560808990045659696008367469961386035348724776960 :=
  by decide +kernel

private theorem block79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,true,true,true] = 460351527391336031563792355179973427128685521335134466355731042859483136 :=
  by decide +kernel

private theorem block80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,false,false,false] = -534802871318701295013498041728793632765867317007291395221867965553049600 :=
  by decide +kernel

private theorem block81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,false,false,true] = 552254736568351777374304592759726251345525823378980792259544654991589376 :=
  by decide +kernel

private theorem block82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,false,true,false] = 415623223995893241825494092526826727116917207835889894649266118873579520 :=
  by decide +kernel

private theorem block83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,false,true,true] = -431632799453831652331424028505712216272127412919755173196170055213121536 :=
  by decide +kernel

theorem Reflected21.blockSum1Part6 :
    (flags6.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      1461449191362324547078863476582992653472560669172654325733032235892736 := by
  simp only [flags6, List.map_cons, List.map_nil,
    block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83]
  decide +kernel
