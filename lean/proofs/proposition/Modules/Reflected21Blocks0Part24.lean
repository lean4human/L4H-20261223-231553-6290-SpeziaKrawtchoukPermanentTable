import Reflected21Data

open Reflected21

private theorem block288 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,false,false] = -79272534965572847622712120191566526949700310412120431025524941318261993111552 :=
  by decide +kernel

private theorem block289 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,false,true] = 96164690632665805175045946785546481542795426213846045584944432309124202496000 :=
  by decide +kernel

private theorem block290 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,true,false] = 21266123934346188425972409401383875868274365470775090163834330121062552961024 :=
  by decide +kernel

private theorem block291 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false,true,true] = -38116078636560038205851073019523116806213399284786000121644229211630105264128 :=
  by decide +kernel

private theorem block292 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,false,false] = 182398721758917365908481045794549972906070997270217276577734902390871975526400 :=
  by decide +kernel

private theorem block293 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,false,true] = -199352161627433638511708543030183456493068116868485041988218533037056458752000 :=
  by decide +kernel

private theorem block294 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,true,false] = -124199715228963854649094840112313505683095689999137724228031767518383387443200 :=
  by decide +kernel

private theorem block295 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true,true,true] = 141110867019179667883065151822941758425660638661293335409171149405694625579008 :=
  by decide +kernel

private theorem block296 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,false,false] = -54987292999234045884923094323614268678535539177711257376343581870901499527168 :=
  by decide +kernel

private theorem block297 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,false,true] = 38082117622968991259413229604659457126050003635145172672259081752412956917760 :=
  by decide +kernel

private theorem block298 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,true,false] = 113219011494325443644220172675374427947421062952788328873984544989869068255232 :=
  by decide +kernel

private theorem block299 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false,true,true] = -96356195180321860329161788085859612354414396876700161101200923786222420099072 :=
  by decide +kernel

theorem Reflected21.blockSum0Part24 :
    (flags24.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -42446175682822907253502678604513148754958414875366559035535773420482461696 := by
  simp only [flags24, List.map_cons, List.map_nil,
    block288, block289, block290, block291, block292, block293, block294, block295, block296, block297, block298, block299]
  decide +kernel
