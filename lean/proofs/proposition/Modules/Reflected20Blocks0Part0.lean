import Reflected20Data

open Reflected20

private theorem block0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,false,false] = 124256294528816983050289886554485779726322653925998592 :=
  by decide +kernel

private theorem block1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,false,true] = -48924224039940034805891440730809293505622098051072000 :=
  by decide +kernel

private theorem block2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,true,false] = 746713877859802623363942913554159238606147521318223872 :=
  by decide +kernel

private theorem block3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false,true,true] = 21655320808816118061703765175326949636150467898873217024 :=
  by decide +kernel

private theorem block4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,false,false] = -26793601043741101776489895438903730717413353459390873600 :=
  by decide +kernel

private theorem block5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,false,true] = -59812010654860499775923281062213865719645106276120133632 :=
  by decide +kernel

private theorem block6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,true,false] = 89368794925834613968200129034920774501186735812477190144 :=
  by decide +kernel

private theorem block7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true,true,true] = 51098610091829111517525712116156387322645059838628855808 :=
  by decide +kernel

private theorem block8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,false,false] = -4044162905610126164885019775582781778232815785266221416448 :=
  by decide +kernel

private theorem block9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,false,true] = 3618953659126573354502913914260025024538981879582780555264 :=
  by decide +kernel

private theorem block10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,true,false] = 3297791632684403299222045987869033582495250934580639694848 :=
  by decide +kernel

private theorem block11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false,true,true] = -2240873400105113119176575147582304887073807333501431709696 :=
  by decide +kernel

private theorem block12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,false,false] = 2556649354516357242982985371634761895382267921179810463744 :=
  by decide +kernel

private theorem block13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,false,true] = -842591471764680310774513272540710359818684851739389067264 :=
  by decide +kernel

private theorem block14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,true,false] = -10245168877319789754045016019903855887722881438584569593856 :=
  by decide +kernel

private theorem block15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true,true,true] = 5377748863554055716531150069264925921707032041458034016256 :=
  by decide +kernel

theorem Reflected20.blockSum0Part0 :
    (flags0.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -2445313984842092814075404101396242137976905980398685650944 := by
  simp only [flags0, List.map_cons, List.map_nil,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15]
  decide +kernel
