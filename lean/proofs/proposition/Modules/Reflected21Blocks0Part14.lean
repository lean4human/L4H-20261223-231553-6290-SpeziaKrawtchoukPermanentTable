import Reflected21Data

open Reflected21

private theorem block168 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,false,false] = -21351619038877359037820385327644952289736244170151259349364234822562023997440 :=
  by decide +kernel

private theorem block169 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,false,true] = 20983648020172533431357167972136344092791052329180892924668709428762152796160 :=
  by decide +kernel

private theorem block170 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,true,false] = 21631221052622250918886488095633256099101377441243330594228415157639189626880 :=
  by decide +kernel

private theorem block171 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,true,true] = -21261890055396094560095160352487181059671771705191560029774733920163913007104 :=
  by decide +kernel

private theorem block172 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,false,false] = 20026325913752560901225136472832329399571568283617166301362346919112401223680 :=
  by decide +kernel

private theorem block173 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,false,true] = -19658339054188424840618770845520394963301595532351670126763501572328412676096 :=
  by decide +kernel

private theorem block174 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,true,false] = -20303644318073744182176681959582085744927956723761068344466740224277474181120 :=
  by decide +kernel

private theorem block175 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,true,true] = 19934298883315197826684291222314341286163178224277133805214286899027965378560 :=
  by decide +kernel

private theorem block176 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,false,false] = -13951494462697670760419633140179148076405557044106110448670493382624677986304 :=
  by decide +kernel

private theorem block177 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,false,true] = 13593795757082921986898257461290796117364409404960340895885841190451161333760 :=
  by decide +kernel

private theorem block178 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,true,false] = 14203900281374447166674033869932138827115899333796286185011983519659784667136 :=
  by decide +kernel

private theorem block179 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,true,true] = -13844874331886533914507335241014285066063885715433163651935257180811321933824 :=
  by decide +kernel

theorem Reflected21.blockSum0Part14 :
    (flags14.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      1328647200084936087408227711158622000474126080318755396622011884831244288 := by
  simp only [flags14, List.map_cons, List.map_nil,
    block168, block169, block170, block171, block172, block173, block174, block175, block176, block177, block178, block179]
  decide +kernel
