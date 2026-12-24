import Reflected20Data

open Reflected20

private theorem block368 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,false,false] = 8505368792288978934984061030794978139514183149949757925022346982195200 :=
  by decide +kernel

private theorem block369 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,false,true] = -8394320829295305972956479855958484100750383526038911449754497462566912 :=
  by decide +kernel

private theorem block370 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,true,false] = -8886215216227010010561104594778417941490288279677135110082559888850944 :=
  by decide +kernel

private theorem block371 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false,true,true] = 8775271994860787216368114752923570539394818328446432663699442242682880 :=
  by decide +kernel

private theorem block372 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,false,false] = -7829533370465000642268222471331167130078991898570394330914510977630208 :=
  by decide +kernel

private theorem block373 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,false,true] = 7718374123043320758891763473044748291359131901231815098944050006327296 :=
  by decide +kernel

private theorem block374 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,true,false] = 8209302181936070061575847691264162610375743947291927481809628330721280 :=
  by decide +kernel

private theorem block375 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true,true,true] = -8098248357348539031035340108727665265790195438859270030535967700418560 :=
  by decide +kernel

private theorem block376 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,false,false] = -9297063470988389410174902688674957491288082000463964641091007723601920 :=
  by decide +kernel

private theorem block377 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,false,true] = 9186559731257622485688469809430595657942850827834026695734070991650816 :=
  by decide +kernel

private theorem block378 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,true,false] = 9678279922242864889329014626889176354085546747736608911605401093406720 :=
  by decide +kernel

private theorem block379 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false,true,true] = -9567881354395629280617393684997814202268125918420571981215824703651840 :=
  by decide +kernel

private theorem block380 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,false,false] = 8618782143329776940342324643479623771913948145156313550902749944610816 :=
  by decide +kernel

private theorem block381 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,false,true] = -8508162922351404236664566651028385457492405592074981491465291302961152 :=
  by decide +kernel

private theorem block382 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,true,false] = -8998926650370692764817814564652210545714880047836378719357597825105920 :=
  by decide +kernel

private theorem block383 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true,true,true] = 8888413282230320202163443051602195165403582696461895431383876947148800 :=
  by decide +kernel

theorem Reflected20.blockSum0Part23 :
    (flags23.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -252229859752785540720051604883546957832829995315691046043648 := by
  simp only [flags23, List.map_cons, List.map_nil,
    block368, block369, block370, block371, block372, block373, block374, block375, block376, block377, block378, block379, block380, block381, block382, block383]
  decide +kernel
