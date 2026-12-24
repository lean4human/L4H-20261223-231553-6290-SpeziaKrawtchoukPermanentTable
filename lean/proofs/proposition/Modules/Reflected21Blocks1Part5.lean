import Reflected21Data

open Reflected21

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,true,false,false] = 196369975164812269018268871813712203088229048389723900794096328900608 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,true,false,true] = -213142089014479866501438342386123773161252939127029757864461729792000 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,true,true,false] = -177501752354594892718661778422330442188301989827530911863795781468160 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,true,true,true] = 192972157909697242073495062377256105548805167744045687997170387517440 :=
  by decide +kernel

private theorem block64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,false,false,false] = 543710258740431513165969348878274011327116946816144020642582685200416768 :=
  by decide +kernel

private theorem block65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,false,false,true] = -552275683564632305179462683770382145305326490580079359256046314593452032 :=
  by decide +kernel

private theorem block66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,false,true,false] = -397050286671406712743630807439508395476202084595582912055238071418880000 :=
  by decide +kernel

private theorem block67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,false,true,true] = 404448125366163310388641648082307724334795452099107891088969546233544704 :=
  by decide +kernel

private theorem block68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,true,false,false] = -979534258854151314778281635231258601501409033545871604406848751604334592 :=
  by decide +kernel

private theorem block69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,true,false,true] = 987323059104610631792116834548455046879776578088455154600977952346734592 :=
  by decide +kernel

private theorem block70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,true,true,false] = 827814963682350560058563824635762144157696000996507333342199805483417600 :=
  by decide +kernel

private theorem block71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,true,true,true] = -834454668858740946218212980107769800514334852056261165928953830562594816 :=
  by decide +kernel

theorem Reflected21.blockSum1Part5 :
    (flags5.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -19792763669828762424786590737502004600003490401433053293969709989888 := by
  simp only [flags5, List.map_cons, List.map_nil,
    block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71]
  decide +kernel
