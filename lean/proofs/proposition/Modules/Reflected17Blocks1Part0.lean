import Reflected17Data

open Reflected17

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false] = -105737358590283636363779023095359078400 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true] = -158532258918789318030491489278309171200 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false] = -12117391302275718514978304416796293201920 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true] = -44358341938256493147067402890041446367232 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false] = 45505329371071654210429321744270743306240 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true] = -250639534760867624867784181833138217943040 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false] = 817061545817147902143968851292845208764416 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true] = -593371349864931527989010139601792986513408 :=
  by decide +kernel

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false] = -38240671467523261445768906356924962765275136 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true] = 37987124150693715956539552089600839525597184 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false] = 44339395893097273250448555381995375092039680 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true] = -43311418576792039067034978313346552640307200 :=
  by decide +kernel

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false] = 11148455936514060998556236660973841296654336 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true] = -12778371993405938356700222737026899251298304 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false] = -19099275620012334050394369529649946804879360 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true] = 19971953252631085846929955106905907338936320 :=
  by decide +kernel

theorem Reflected17.blockSum1Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -20992437093057748543013823689424868737024 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15]
  decide +kernel
