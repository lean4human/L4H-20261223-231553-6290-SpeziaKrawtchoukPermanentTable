import Reflected21Data

open Reflected21

private theorem block228 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,false,false] = 4670178218872875516212908723790941592778853857783709715656160761190843154432 :=
  by decide +kernel

private theorem block229 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,false,true] = -4515586605672298372031546025910254278636766860120053905123931440093427924992 :=
  by decide +kernel

private theorem block230 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,true,false] = -4640175265516332104543087311731883016166519969678163499753157431311089008640 :=
  by decide +kernel

private theorem block231 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,true,true] = 4484963597177742736687373779526402580181155402128682256389605763195051442176 :=
  by decide +kernel

private theorem block232 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,false,false] = 6469900999409272719929654916719497160766560689342172035738734592298349232128 :=
  by decide +kernel

private theorem block233 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,false,true] = -6311698484660019539494519410215192313372918547351394571691601635569901240320 :=
  by decide +kernel

private theorem block234 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,true,false] = -6432868685842136174629576197823840658456666696854084709362408914331346403328 :=
  by decide +kernel

private theorem block235 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,true,true] = 6274053073237711466394061784534579263433163235742833967656657589863006076928 :=
  by decide +kernel

private theorem block236 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,false,false] = -6146785357015365806562090903240743481137791770797455803556969643521402208256 :=
  by decide +kernel

private theorem block237 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,false,true] = 5988231326918191519869626619035701096172277203134860433051165493040141828096 :=
  by decide +kernel

private theorem block238 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,true,false] = 6108723479209899158675636456690832989229600800603874732886491886781623959552 :=
  by decide +kernel

private theorem block239 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,true,true] = -5949557409716396747815537015805285844811718433571761061456609156553647325184 :=
  by decide +kernel

theorem Reflected21.blockSum0Part19 :
    (flags19.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -621113596855627307094584429244910020771089636780409565862135011798417408 := by
  simp only [flags19, List.map_cons, List.map_nil,
    block228, block229, block230, block231, block232, block233, block234, block235, block236, block237, block238, block239]
  decide +kernel
