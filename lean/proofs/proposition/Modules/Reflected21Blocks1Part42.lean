import Reflected21Data

open Reflected21

private theorem block504 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,false,false,false] = -855854461085133576515271828885121879955073232304152616198560389035485487431680 :=
  by decide +kernel

private theorem block505 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,false,false,true] = 859789838628513381775537571253941776793468379190087665800711078469184908165120 :=
  by decide +kernel

private theorem block506 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,false,true,false] = 825216651346569770233333060392361210186547247895920938363691852511988850622464 :=
  by decide +kernel

private theorem block507 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,false,true,true] = -829160737768019110314710497635206960883712728832970219908747479268481984102400 :=
  by decide +kernel

private theorem block508 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,true,false,false] = 904609401449630708673251073572749215943218932358378452412190841108369913151488 :=
  by decide +kernel

private theorem block509 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,true,false,true] = -908559181840964745791644236116681832965537988348217843991278404553993063759872 :=
  by decide +kernel

private theorem block510 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,true,true,false] = -873847385954119020878444295581709168711211261701179908355417518902659059286016 :=
  by decide +kernel

private theorem block511 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,true,true,true] = 877805780909254359188128405002648142742863536163324422696732158057563878850560 :=
  by decide +kernel

theorem Reflected21.blockSum1Part42 :
    (flags42.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -94314268233629820747997019496849437115578809109180677861613512043790336 := by
  simp only [flags42, List.map_cons, List.map_nil,
    block504, block505, block506, block507, block508, block509, block510, block511]
  decide +kernel
