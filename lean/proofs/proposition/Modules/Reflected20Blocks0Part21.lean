import Reflected20Data

open Reflected20

private theorem block336 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,false,false] = -7314045316156564489166866904745745788497992423085856474488205710721024 :=
  by decide +kernel

private theorem block337 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,false,true] = 7200091901744279165207344514096266371974790861559914391128322439380992 :=
  by decide +kernel

private theorem block338 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,true,false] = 7697773252419066750086286678304579043199735563774091565836924081930240 :=
  by decide +kernel

private theorem block339 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false,true,true] = -7583899227340768296907433859535571751098193364132446986209503618269184 :=
  by decide +kernel

private theorem block340 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,false,false] = 6632833323312980676231174748469355070350436591791116453442030049165312 :=
  by decide +kernel

private theorem block341 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,false,true] = -6518751108102368559637445298281439770076836709447066148212397257523200 :=
  by decide +kernel

private theorem block342 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,true,false] = -7015444623305290545634157682006375475689571001507899801229895017693184 :=
  by decide +kernel

private theorem block343 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true,true,true] = 6901442479835549449844347524088736506085114128217836082152181701017600 :=
  by decide +kernel

private theorem block344 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,false,false] = 8088338731649237326499440648585321413791022176061944066995528723857408 :=
  by decide +kernel

private theorem block345 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,false,true] = -7975027123272956761203713217769511738266542904279868855435718083739648 :=
  by decide +kernel

private theorem block346 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,true,false] = -8472521519810644080006156310792879778301232248697116896005004011241472 :=
  by decide +kernel

private theorem block347 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false,true,true] = 8359289735765068834286378660397546766999974073690117666252738132967424 :=
  by decide +kernel

private theorem block348 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,false,false] = -7405291307417766687914274043523568619738104483397289115251335074152448 :=
  by decide +kernel

private theorem block349 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,false,true] = 7291846700152236180473051490482008204056509438117112223941811136102400 :=
  by decide +kernel

private theorem block350 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,true,false] = 7788363107117147060456576929583589794153707177143841619685608987295744 :=
  by decide +kernel

private theorem block351 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true,true,true] = -7674999006307144343272128243812897730023599308159009024984120242995200 :=
  by decide +kernel

theorem Reflected20.blockSum0Part21 :
    (flags21.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      282061679342425633539412518919217567649420767618966235381760 := by
  simp only [flags21, List.map_cons, List.map_nil,
    block336, block337, block338, block339, block340, block341, block342, block343, block344, block345, block346, block347, block348, block349, block350, block351]
  decide +kernel
