import Reflected20Data

open Reflected20

private theorem block16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,false,false] = -407199629605852525124427276725352707944153251080963717332992 :=
  by decide +kernel

private theorem block17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,false,true] = 349325819424384098300815894274765923361151569856075367710720 :=
  by decide +kernel

private theorem block18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,true,false] = 377518008704776530648419332066231698811560980376740413046784 :=
  by decide +kernel

private theorem block19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false,true,true] = -319895900760121249773498802544280072636132770995166301388800 :=
  by decide +kernel

private theorem block20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,false,false] = 155453564358217605204323122223654912849230480065902369832960 :=
  by decide +kernel

private theorem block21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,false,true] = -106785606792369995076420655663682241913365088470340133191680 :=
  by decide +kernel

private theorem block22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,true,false] = -135015429173483402369886592372398655320524579576552305459200 :=
  by decide +kernel

private theorem block23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true,true,true] = 98086738575037408672018735408359851148107611643649233780736 :=
  by decide +kernel

private theorem block24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,false,false] = 535766274793111899763571787504734793717354661473659262074880 :=
  by decide +kernel

private theorem block25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,false,true] = -582347761716876075278330237334534467075516576034466037760000 :=
  by decide +kernel

private theorem block26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,true,false] = -513663121590850085199304267052329311143840367161046995042304 :=
  by decide +kernel

private theorem block27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,true,true] = 520627809324082125665615572607243171181419021348898865152000 :=
  by decide +kernel

private theorem block28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,false,false] = -726642179926899853874520892798913984736098341556206373437440 :=
  by decide +kernel

private theorem block29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,false,true] = 744481035790920246194013647377005970633681109197710277214208 :=
  by decide +kernel

private theorem block30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,true,false] = 663489958450403308722829884160350490668807073024386080440320 :=
  by decide +kernel

private theorem block31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,true,true] = -651695335473889847479279728970653208559308191490587072921600 :=
  by decide +kernel

theorem Reflected20.blockSum0Part1 :
    (flags1.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      1504244380590188995939522160202163042373340621692932718592 := by
  simp only [flags1, List.map_cons, List.map_nil,
    block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31]
  decide +kernel
