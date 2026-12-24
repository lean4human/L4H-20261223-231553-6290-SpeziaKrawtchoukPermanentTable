import Reflected21Data

open Reflected21

private theorem block456 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,false,false,false] = -629697564016789020495475968985237294070294659029751988785157365819224411340800 :=
  by decide +kernel

private theorem block457 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,false,false,true] = 634672309513828002096070256398049486114755805683192470197205994573483412029440 :=
  by decide +kernel

private theorem block458 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,false,true,false] = 597984734693794931031205421174382521506904519787706317297151661063052717981696 :=
  by decide +kernel

private theorem block459 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,false,true,true] = -602965818271053242242955476872468885946645486634546303165759229430948241080320 :=
  by decide +kernel

private theorem block460 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,true,false,false] = 682304674858573521420843618806631635610991643236419634974880776203987991920640 :=
  by decide +kernel

private theorem block461 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,true,false,true] = -687294740971815647136041636492782705344015557909878709125899677403631929262080 :=
  by decide +kernel

private theorem block462 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,true,true,false] = -650457282284158160389888830913529848084182386898331067005866796277645784907776 :=
  by decide +kernel

private theorem block463 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,true,true,true] = 655453589257664029710671503314913078255438525625757727694377066776426971136000 :=
  by decide +kernel

private theorem block464 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,false,false,false] = -913332395297156486111459342179240841825875424689876363712929643869778516901888 :=
  by decide +kernel

private theorem block465 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,false,false,true] = 917657254482582064618605825142389312859944679238540390671765957977234525388800 :=
  by decide +kernel

private theorem block466 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,false,true,false] = 882790471116182527736202555046138164618451973515780682739273392059622677807104 :=
  by decide +kernel

private theorem block467 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,false,true,true] = -887123518692961750008075882585598702507958837668476966428945436521255959265280 :=
  by decide +kernel

theorem Reflected21.blockSum1Part38 :
    (flags38.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -8285611309229770297958146354078812485205743464174649903300668676546494464 := by
  simp only [flags38, List.map_cons, List.map_nil,
    block456, block457, block458, block459, block460, block461, block462, block463, block464, block465, block466, block467]
  decide +kernel
