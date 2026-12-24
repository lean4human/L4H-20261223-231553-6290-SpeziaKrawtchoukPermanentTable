import Reflected21Data

open Reflected21

private theorem block228 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,true,false,false] = 4557666184601838547876432532271864762171714275067630374203501740713809281024 :=
  by decide +kernel

private theorem block229 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,true,false,true] = -4397387488612184804610161900579509474336135235223272184904327904642558066688 :=
  by decide +kernel

private theorem block230 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,true,true,false] = -4528432151630897525193479994330380804071872290541099233016178409187122872320 :=
  by decide +kernel

private theorem block231 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,true,true,true] = 4367517681789715756081250272671134021874677376361004777359719806582403366912 :=
  by decide +kernel

private theorem block232 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,false,false,false] = 6412753373448657496905714032248998330820666586335916008922859046605139476480 :=
  by decide +kernel

private theorem block233 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,false,false,true] = -6248804996682430369052515655327929735276637726731296624617920806984100085760 :=
  by decide +kernel

private theorem block234 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,false,true,false] = -6376333249703382292463768368196686911593163272589320859371066832394257432576 :=
  by decide +kernel

private theorem block235 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,false,true,true] = 6211756171868389206303683539376305382564167401338177745085998228025406128128 :=
  by decide +kernel

private theorem block236 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,true,false,false] = -6075067476972031272340782143552421530999275846266814398148062579076336975872 :=
  by decide +kernel

private theorem block237 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,true,false,true] = 5910731486856482216653619092700382155556800288850862112625870995094635544576 :=
  by decide +kernel

private theorem block238 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,true,true,false] = 6037572868942784066349283131861221389155876057020315606195953244742774423552 :=
  by decide +kernel

private theorem block239 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,true,true,true] = -5872609232627778294508012244693143504661225981532278363994185201176660672512 :=
  by decide +kernel

theorem Reflected21.blockSum1Part19 :
    (flags19.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -636828720837267998737705550165918794408367910175039657838671696867885056 := by
  simp only [flags19, List.map_cons, List.map_nil,
    block228, block229, block230, block231, block232, block233, block234, block235, block236, block237, block238, block239]
  decide +kernel
