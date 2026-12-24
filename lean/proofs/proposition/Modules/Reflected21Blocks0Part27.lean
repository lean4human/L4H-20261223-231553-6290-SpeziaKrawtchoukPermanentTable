import Reflected21Data

open Reflected21

private theorem block324 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,false,false] = 1760817070192014541635816931361508611675107840626006929984414602411788201885696 :=
  by decide +kernel

private theorem block325 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,false,true] = -1776417362455309743696694430642004944272232432682153694285021733835993948094464 :=
  by decide +kernel

private theorem block326 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,true,false] = -1701408298975695007939763312488194619860499633595529025770085416133011563347968 :=
  by decide +kernel

private theorem block327 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,true,true] = 1716997493756542279793551132055324147970280867775238950324573213698312617590784 :=
  by decide +kernel

private theorem block328 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,false,false] = 1503273987443348530548277238183044061954790472071702912699863242359568544563200 :=
  by decide +kernel

private theorem block329 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,false,true] = -1518970514745876768447573076682625710792829678322890626331916492754465864024064 :=
  by decide +kernel

private theorem block330 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,true,false] = -1443978999767528176199248381168368825003953134087256657461830647007116777226240 :=
  by decide +kernel

private theorem block331 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,true,true] = 1459664440418275269209135749167484679767868498373184466407966595922831184232448 :=
  by decide +kernel

private theorem block332 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,false,false] = -1607896919717767628897750028817923647914820721500012946322035932989111161323520 :=
  by decide +kernel

private theorem block333 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,false,true] = 1623603289582439066882509488851760976856720766375448098549637833334176425705472 :=
  by decide +kernel

private theorem block334 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,true,false] = 1548402510069687402916010925143906544423205961564595666395791556956396204326912 :=
  by decide +kernel

private theorem block335 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,true,true] = -1564097688201483314094946740199996987659862270471556485486831374846386113609728 :=
  by decide +kernel

theorem Reflected21.blockSum0Part27 :
    (flags27.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -10992401353548290674505236085712856223463873222411295474552883012249321472 := by
  simp only [flags27, List.map_cons, List.map_nil,
    block324, block325, block326, block327, block328, block329, block330, block331, block332, block333, block334, block335]
  decide +kernel
