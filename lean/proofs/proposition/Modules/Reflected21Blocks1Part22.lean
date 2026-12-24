import Reflected21Data

open Reflected21

private theorem block264 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,false,false,false] = -333917748865580291769618898709263529018947503379032490477559349558865974788096 :=
  by decide +kernel

private theorem block265 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,false,false,true] = 353413208146846070005781195057528271825499049260133421440586717269412110401536 :=
  by decide +kernel

private theorem block266 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,false,true,false] = 272284595895476614818392969165464814091385219635156348815647815462373143085056 :=
  by decide +kernel

private theorem block267 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,false,true,true] = -291734362072153329826462374337562723452536919826831295021852465453068458131456 :=
  by decide +kernel

private theorem block268 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,true,false,false] = 445240590917969987812728881452532211573962096490992834066343550588553583919104 :=
  by decide +kernel

private theorem block269 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,true,false,true] = -464796902710578394378094961467243638469631532572606228050052083938834822201344 :=
  by decide +kernel

private theorem block270 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,true,true,false] = -383403942313941902722038031793820606473828591427121515652397902959145855746048 :=
  by decide +kernel

private theorem block271 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,true,true,true] = 402914463851224082292342553372872405230787152897194428063470841023168545554432 :=
  by decide +kernel

private theorem block272 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,false,false,false] = -943580794856059122590851014148678072263536211766426627186238793162063391752192 :=
  by decide +kernel

private theorem block273 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,false,false,true] = 962273780265108853472861852860078412557362354804285489589551011563244630310912 :=
  by decide +kernel

private theorem block274 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,false,true,false] = 882355825074491445116503202722339280757662426791825832962896967789880908185600 :=
  by decide +kernel

private theorem block275 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,false,true,true] = -901005773067043608373546748558504472440585096233015367418389028677657642926080 :=
  by decide +kernel

theorem Reflected21.blockSum1Part22 :
    (flags22.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      42940265760403857998625615742353917592444674554831132007279946996775911424 := by
  simp only [flags22, List.map_cons, List.map_nil,
    block264, block265, block266, block267, block268, block269, block270, block271, block272, block273, block274, block275]
  decide +kernel
