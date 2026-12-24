import Reflected16Data

open Reflected16

private theorem block40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false] = 59808993576726696016817666599245726879232 :=
  by decide +kernel

private theorem block41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true] = -59639800379596375091261402288451852661248 :=
  by decide +kernel

private theorem block42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false] = -59876124826041918279985549839682670129664 :=
  by decide +kernel

private theorem block43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true] = 59704418766201725932448429627562178973184 :=
  by decide +kernel

private theorem block44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false] = -57743360622017650667188562253394256556544 :=
  by decide +kernel

private theorem block45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true] = 57556072267123131731440670284197953146368 :=
  by decide +kernel

private theorem block46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false] = 57836101545854805233841550852373181255168 :=
  by decide +kernel

private theorem block47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true] = -57646317566065976194747845720395776135680 :=
  by decide +kernel

theorem Reflected16.blockSum0Part5 :
    (flags5.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -17237815561318635042738545515229184 := by
  simp only [flags5, List.map_cons, List.map_nil,
    block40, block41, block42, block43, block44, block45, block46, block47]
  decide +kernel
