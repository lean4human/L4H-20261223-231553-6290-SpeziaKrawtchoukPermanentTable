import Reflected21Data

open Reflected21

private theorem block240 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,false,false] = 4760013435245774165399475224987367774047667577186812604319781306733600702464 :=
  by decide +kernel

private theorem block241 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,false,true] = -4604125807754553120078201542301611040982266417750033799019353071536295641088 :=
  by decide +kernel

private theorem block242 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,true,false] = -4707410625313198941221342200243585785987393256427070409251901208517553422336 :=
  by decide +kernel

private theorem block243 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,true,true] = 4550927971092422060100753356700604343138717579968149842758037337986511667200 :=
  by decide +kernel

private theorem block244 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,false,false] = -4510097707209265586579179549278836087079845204041148020433242351523673931776 :=
  by decide +kernel

private theorem block245 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,false,true] = 4353841669377850159260060276442988253141379722413534900050312151969701036032 :=
  by decide +kernel

private theorem block246 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,true,false] = 4456453524209026762173312058054650789859608912129856859600147938492444311552 :=
  by decide +kernel

private theorem block247 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,true,true] = -4299603507107121566731105269468793101292733349915846446165741569760852705280 :=
  by decide +kernel

private theorem block248 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,false,false] = -6122671199438608243676246191831937380681386693939548983589904970668205670400 :=
  by decide +kernel

private theorem block249 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,false,true] = 5962967569587392945794273309834049439126004741252920617905964478944627392512 :=
  by decide +kernel

private theorem block250 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,true,false] = 6062142118236241537320889666114264137111795993448746375464789117683120472064 :=
  by decide +kernel

private theorem block251 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,true,true] = -5901851317481524600755143518151908541330868058209196048657538589253225676800 :=
  by decide +kernel

theorem Reflected21.blockSum0Part20 :
    (flags20.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      586123444435571007545620857252799070681546117177492981350570550198534144 := by
  simp only [flags20, List.map_cons, List.map_nil,
    block240, block241, block242, block243, block244, block245, block246, block247, block248, block249, block250, block251]
  decide +kernel
