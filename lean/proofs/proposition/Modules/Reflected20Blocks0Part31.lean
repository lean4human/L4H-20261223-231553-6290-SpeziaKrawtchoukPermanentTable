import Reflected20Data

open Reflected20

private theorem block496 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,false,false] = -1961729203237260034387995321175820502621806364802259167809620043366400 :=
  by decide +kernel

private theorem block497 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,false,true] = 1892831307045913667017166181049508971603012979989030865241802304126976 :=
  by decide +kernel

private theorem block498 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,true,false] = 2253205667047940906040807975429519173092416254574461989584548627742720 :=
  by decide +kernel

private theorem block499 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false,true,true] = -2184470817733101720894960467601821183247782331647572016936318687772672 :=
  by decide +kernel

private theorem block500 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,false,false] = 1560625523341734846692326329033102706665702510177402545316371581894656 :=
  by decide +kernel

private theorem block501 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,false,true] = -1491667373771966400606617473167856744878913391528108473129154868412416 :=
  by decide +kernel

private theorem block502 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,true,false] = -1850952859478847934766893543248367932447284727153359096125689327255552 :=
  by decide +kernel

private theorem block503 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true,true,true] = 1782158382637933068901844329125424291143186551206768550438948170629120 :=
  by decide +kernel

private theorem block504 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,false,false] = 2435730758106284367696996078907085322930689223567320948365300265385984 :=
  by decide +kernel

private theorem block505 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,false,true] = -2366927157411196042206803246230730299559605141168560382713271242719232 :=
  by decide +kernel

private theorem block506 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,true,false] = -2728297928194822983179729418265564635272836706346391474686872518656000 :=
  by decide +kernel

private theorem block507 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,true,true] = 2659657614969047312601246580130143135490756848373584266980740187553792 :=
  by decide +kernel

private theorem block508 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,false,false] = -2031186484484376139602424519207538691767223562407948667289797920817152 :=
  by decide +kernel

private theorem block509 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,false,true] = 1962318368184187567684474420887191751064196466847776907871295457198080 :=
  by decide +kernel

private theorem block510 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,true,false] = 2322610975602840122769279624011088764865701655111555153642799321055232 :=
  by decide +kernel

private theorem block511 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,true,true] = -2253906772416637199038051255549290182792374858630973880835346289131520 :=
  by decide +kernel

theorem Reflected20.blockSum0Part31 :
    (flags31.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      207673404720666274126073944267835406162728067915735017455616 := by
  simp only [flags31, List.map_cons, List.map_nil,
    block496, block497, block498, block499, block500, block501, block502, block503, block504, block505, block506, block507, block508, block509, block510, block511]
  decide +kernel
