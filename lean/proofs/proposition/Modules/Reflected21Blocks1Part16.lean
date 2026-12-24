import Reflected21Data

open Reflected21

private theorem block192 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,false,false,false] = 497410108364387689312140629285267925395275483805924185022125322843612774400 :=
  by decide +kernel

private theorem block193 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,false,false,true] = -346766843701843458931623068445051197105978189768432749760300715114946887680 :=
  by decide +kernel

private theorem block194 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,false,true,false] = -536896997210614174559415528579998028731594618170071330843506841439526977536 :=
  by decide +kernel

private theorem block195 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,false,true,true] = 385638546888678367153307722747866282890639967508286833859721837698403532800 :=
  by decide +kernel

private theorem block196 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,true,false,false] = -164343452259186715860668349110696273695459122999435978815626711917689569280 :=
  by decide +kernel

private theorem block197 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,true,false,true] = 13301408391830936153476602549379114210247227961088081138791920764519972864 :=
  by decide +kernel

private theorem block198 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,true,true,false] = 202766618769410679054589683420682242100698423419098984649210442959969845248 :=
  by decide +kernel

private theorem block199 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,true,true,true] = -51110361797391817600001682164153944969784522518709593830656495285016985600 :=
  by decide +kernel

private theorem block200 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,false,false,false] = -1778116679883159837537098645657978996369091144643619066173558648266534420480 :=
  by decide +kernel

private theorem block201 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,false,false,true] = 1623769416280309886760523247616319580499678435591238797108315979787324620800 :=
  by decide +kernel

private theorem block202 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,false,true,false] = 1809542435753931145433490783652035166969410453286259381109316405881628262400 :=
  by decide +kernel

private theorem block203 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,false,true,true] = -1654588337015874561015652990245011908661102098493225465999232439397891702784 :=
  by decide +kernel

theorem Reflected21.blockSum1Part16 :
    (flags16.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      605862580478138363068405068659962532940294978402077464600058513852465152 := by
  simp only [flags16, List.map_cons, List.map_nil,
    block192, block193, block194, block195, block196, block197, block198, block199, block200, block201, block202, block203]
  decide +kernel
