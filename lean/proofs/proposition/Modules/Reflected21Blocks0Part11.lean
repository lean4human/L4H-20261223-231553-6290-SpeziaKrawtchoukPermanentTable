import Reflected21Data

open Reflected21

private theorem block132 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,false,false] = 6855088734006215085041475441506796241408163932257476545555616622724723507200 :=
  by decide +kernel

private theorem block133 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,false,true] = -6509244981132707175522292133286520946250995464999931948669702683412844773376 :=
  by decide +kernel

private theorem block134 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,true,false] = -7233421089599089394049480139120714409052801116351779419378021835293547560960 :=
  by decide +kernel

private theorem block135 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true,true,true] = 6886247778830045634982910395799266084864491590977392945949434067658169384960 :=
  by decide +kernel

private theorem block136 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,false,false] = 11435939781052816701358728782124856702368671718165476707997560763647021547520 :=
  by decide +kernel

private theorem block137 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,false,true] = -11083501403612851315016407471123321712871098598968604787209066804807519436800 :=
  by decide +kernel

private theorem block138 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,true,false] = -11803456450856915799695695202487817293663829470725175013720429951220113735680 :=
  by decide +kernel

private theorem block139 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false,true,true] = 11449697008935341351079647071104661787395284786081683676610504881071393341440 :=
  by decide +kernel

private theorem block140 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,false,false] = -10146892604391757517383950800016945881767923482850498844916479097670866042880 :=
  by decide +kernel

private theorem block141 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,false,true] = 9794321119197454452654074670315151614196043515477053314542899497359493824512 :=
  by decide +kernel

private theorem block142 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,true,false] = 10512258396157327438185695139005576648484547589598179139317322737556809318400 :=
  by decide +kernel

private theorem block143 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true,true,true] = -10158367164028507159235550445916788732936277390606662532233176039984853942272 :=
  by decide +kernel

theorem Reflected21.blockSum0Part11 :
    (flags11.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -1330875442627697600844692095799897825722391945390216153537842372134567936 := by
  simp only [flags11, List.map_cons, List.map_nil,
    block132, block133, block134, block135, block136, block137, block138, block139, block140, block141, block142, block143]
  decide +kernel
