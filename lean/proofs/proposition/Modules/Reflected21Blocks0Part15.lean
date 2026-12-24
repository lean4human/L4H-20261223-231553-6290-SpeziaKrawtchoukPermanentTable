import Reflected21Data

open Reflected21

private theorem block180 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,false,false] = 12738335307367943691948051468767867163995971135431094986329134722133090369536 :=
  by decide +kernel

private theorem block181 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,false,true] = -12380582924669549902594448340819824884149449490054255346256175548185014435840 :=
  by decide +kernel

private theorem block182 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,true,false] = -12988474461933719272085480017893858563479955573477156174259326919332855808000 :=
  by decide +kernel

private theorem block183 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,true,true] = 12629396230745640307979330317115819658071495025571024905436612142928651878400 :=
  by decide +kernel

private theorem block184 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,false,false] = 17490115305488166528217537139853024532449354346511051565995176662516350582784 :=
  by decide +kernel

private theorem block185 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,false,true] = -17125488489992461338221806740862088806113757107942086710963427346004813283328 :=
  by decide +kernel

private theorem block186 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,true,false] = -17729455372189561430582048908975628109449028177566811168850653556926591270912 :=
  by decide +kernel

private theorem block187 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,true,true] = 17363510508732328389425542329268756403221195365034954760792779491317508997120 :=
  by decide +kernel

private theorem block188 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,false,false] = -16259911077593494192389587627556335814394027844341909996045131488081800593408 :=
  by decide +kernel

private theorem block189 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,false,true] = 15895229352427013143068176697753952764794140904553514228228900896724488290304 :=
  by decide +kernel

private theorem block190 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,true,false] = 16497027520159226215959280158059867198876150847291054895809866763146400628736 :=
  by decide +kernel

private theorem block191 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,true,true] = -16131029138082138210043390910981551122608721303423539553787326156816104030208 :=
  by decide +kernel

theorem Reflected21.blockSum0Part15 :
    (flags15.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -1327239540606069318844436269999578786631872413063607569570336580688674816 := by
  simp only [flags15, List.map_cons, List.map_nil,
    block180, block181, block182, block183, block184, block185, block186, block187, block188, block189, block190, block191]
  decide +kernel
