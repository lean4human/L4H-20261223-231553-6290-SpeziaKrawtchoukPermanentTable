import Reflected21Data

open Reflected21

private theorem block180 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,true,false,false] = 12214797865025584442434313443580443702491493911696405322117323566413284114432 :=
  by decide +kernel

private theorem block181 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,true,false,true] = -11845476175603370373744977488515641339604878590328088174175427867868250767360 :=
  by decide +kernel

private theorem block182 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,true,true,false] = -12471164514265348892098945306837345473902708745522261573634279954891973591040 :=
  by decide +kernel

private theorem block183 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,true,true,true] = 12100480187346183901371712690251965962090045175878125380793477744781468631040 :=
  by decide +kernel

private theorem block184 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,false,false,false] = 17091239137895677584016810203020340470143915803307008869166871889531224719360 :=
  by decide +kernel

private theorem block185 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,false,false,true] = -16714952057560020767919041162392553917044778256603483390342533380632557387776 :=
  by decide +kernel

private theorem block186 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,false,true,false] = -17336537101088162852958256620821085961132017139631488673615472804865297612800 :=
  by decide +kernel

private theorem block187 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,false,true,true] = 16958895333013213682878188276056053029729582745558371079382095264136675983360 :=
  by decide +kernel

private theorem block188 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,true,false,false] = -15829180056319232226240286508001193992058944352067320362336098635906189099008 :=
  by decide +kernel

private theorem block189 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,true,false,true] = 15452801713966675683192115977101596176340842106786846065755168460020209680384 :=
  by decide +kernel

private theorem block190 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,true,true,false] = 16072208580064667969556413452476179997411967233603800482483807848877726367744 :=
  by decide +kernel

private theorem block191 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,true,true,true] = -15694476917760650527097914164969912439676649763259064384002000228135932526592 :=
  by decide +kernel

theorem Reflected21.blockSum1Part15 :
    (flags15.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -1364005284782376609867209051153785212129870581149358407068098539611488256 := by
  simp only [flags15, List.map_cons, List.map_nil,
    block180, block181, block182, block183, block184, block185, block186, block187, block188, block189, block190, block191]
  decide +kernel
