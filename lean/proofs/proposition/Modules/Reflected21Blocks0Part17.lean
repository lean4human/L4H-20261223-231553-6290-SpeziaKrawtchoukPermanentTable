import Reflected21Data

open Reflected21

private theorem block204 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,false,false] = 1482509808434651287192743455627791658842965994115796333973404601238874488832 :=
  by decide +kernel

private theorem block205 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,false,true] = -1333112120059015038936582480324598845316964720059130968893239697581002457088 :=
  by decide +kernel

private theorem block206 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,true,false] = -1510158639516667607160319042653683201116554722937631899562338688116801404928 :=
  by decide +kernel

private theorem block207 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,true,true] = 1360168556134773555923456003824700450933005458123467254278303884383774310400 :=
  by decide +kernel

private theorem block208 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,false,false] = -655544818050103499325382821047429027584203090253103321903447881778831818752 :=
  by decide +kernel

private theorem block209 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,false,true] = 508089854751843453051989600726627403177243365018741194289203765990580551680 :=
  by decide +kernel

private theorem block210 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,true,false] = 666685523842305539502739907467892695530298854104425941333828010354994577408 :=
  by decide +kernel

private theorem block211 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,true,true] = -518654132442715646493014658900762502531532363150189094741599870541071646720 :=
  by decide +kernel

private theorem block212 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,false,false] = 401347882028919087280881724849711971105531420655509893146670955956646445056 :=
  by decide +kernel

private theorem block213 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,false,true] = -253510478019178517415747111663604114851003013820558938892341429987411230720 :=
  by decide +kernel

private theorem block214 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,true,false] = -411496735468285807824206353211235691687791575528442045173463303884007014400 :=
  by decide +kernel

private theorem block215 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,true,true] = 263083868269742717535902203327631576198596694574052567185915355960965070848 :=
  by decide +kernel

theorem Reflected21.blockSum0Part17 :
    (flags17.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -591430093730476667539571976957627300407699157063084959104298003290128384 := by
  simp only [flags17, List.map_cons, List.map_nil,
    block204, block205, block206, block207, block208, block209, block210, block211, block212, block213, block214, block215]
  decide +kernel
