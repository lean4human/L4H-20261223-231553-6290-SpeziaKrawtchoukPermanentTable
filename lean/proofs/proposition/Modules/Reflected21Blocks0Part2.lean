import Reflected21Data

open Reflected21

private theorem block24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,false,false] = 4535160915547523271839484755583649403769826618625994636900597497856 :=
  by decide +kernel

private theorem block25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,false,true] = -3416411177430189062955344454301263831995916898845669121476287004672 :=
  by decide +kernel

private theorem block26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,true,false] = -5247243572299218786152450475590960323704628536113610505537663795200 :=
  by decide +kernel

private theorem block27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false,true,true] = 4215769557279246570642600213519768627960504312055671662353116561408 :=
  by decide +kernel

private theorem block28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,false,false] = -3545679494213252326511013372684118855534351506264993448397868367872 :=
  by decide +kernel

private theorem block29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,false,true] = 3107080122207778527458231959497201993861221423840334395052795101184 :=
  by decide +kernel

private theorem block30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,true,false] = 4036337049882642375188407703530836687636107685015072894838118547456 :=
  by decide +kernel

private theorem block31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true,true,true] = -3595845948416753748552264004090436627533012893475949296458733191168 :=
  by decide +kernel

private theorem block32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,false,false] = -1301835052873950766673336104353170694997821444850095755095490967896064 :=
  by decide +kernel

private theorem block33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,false,true] = 1276403395122783253288873979157456396747202234534456779220568349081600 :=
  by decide +kernel

private theorem block34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,true,false] = 1416142816947647379813795910833912984504699524043067392823540517437440 :=
  by decide +kernel

private theorem block35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,true,true] = -1386553942885362632696417924218002358196465026070971049560763478835200 :=
  by decide +kernel

theorem Reflected21.blockSum0Part2 :
    (flags2.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      4246383763675010553873513745661005132075037861294218605128495136768 := by
  simp only [flags2, List.map_cons, List.map_nil,
    block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35]
  decide +kernel
