import Reflected21Data

open Reflected21

private theorem block504 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,false,false] = -796541606003139563368059816191917899717039994102611367261746789114672920395776 :=
  by decide +kernel

private theorem block505 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,false,true] = 800017692748585447573111399001299723059218895446744079696298372669989181194240 :=
  by decide +kernel

private theorem block506 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,true,false] = 767351602724957925222135163968843510660340287854388565946119975928312088231936 :=
  by decide +kernel

private theorem block507 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false,true,true] = -770838258721654859049225348642286637818874228932740956409910563004333896499200 :=
  by decide +kernel

private theorem block508 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,false,false] = 844202437647283453036120396291333581772006317376696237868466733111118791704576 :=
  by decide +kernel

private theorem block509 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,false,true] = -847690275308876784049955189708776186998646602338855600646042295679215541944320 :=
  by decide +kernel

private theorem block510 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,true,false] = -814890801863238556883135143836521496958652953828599205356396523535217689886720 :=
  by decide +kernel

private theorem block511 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true,true,true] = 818389119085872645288139266018679312818296113625438205023368306990970516275200 :=
  by decide +kernel

theorem Reflected21.blockSum0Part42 :
    (flags42.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -89690210292230869273099346093183352164899540041139842782633049471320064 := by
  simp only [flags42, List.map_cons, List.map_nil,
    block504, block505, block506, block507, block508, block509, block510, block511]
  decide +kernel
