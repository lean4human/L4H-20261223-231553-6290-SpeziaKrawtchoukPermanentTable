import Reflected20Data

open Reflected20

private theorem block32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,false,false] = -64353179480094986027269799861367407549785491540744971118182400 :=
  by decide +kernel

private theorem block33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,false,true] = 63635887684170276660098064903078939456928593948101058672721920 :=
  by decide +kernel

private theorem block34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,true,false] = 79053711451492514651316530420337513397533388178667979659018240 :=
  by decide +kernel

private theorem block35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false,true,true] = -77830663172007265261778825143121946657158108120474792478375936 :=
  by decide +kernel

private theorem block36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,false,false] = 58041536815786000327157845783927294762268283493849419585945600 :=
  by decide +kernel

private theorem block37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,false,true] = -57368265995033904868913165679817055155099985070461775406694400 :=
  by decide +kernel

private theorem block38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,true,false] = -72482819085064376294339753077632114060547366532287761846632448 :=
  by decide +kernel

private theorem block39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true,true,true] = 71326623021812425885685184719935351850636587597599453606838272 :=
  by decide +kernel

private theorem block40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,false,false] = 19503531649044693980085816510221203463768134673892909420380160 :=
  by decide +kernel

private theorem block41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,false,true] = -21489609820614853068125497905192054178339033457823962999291904 :=
  by decide +kernel

private theorem block42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,true,false] = -35846538981436661468994097334408425641318834807668712092467200 :=
  by decide +kernel

private theorem block43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false,true,true] = 37282537246029516484157653060182973492377360346535067452964864 :=
  by decide +kernel

private theorem block44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,false,false] = -11398346354490335990132292719371514092158503201075892741734400 :=
  by decide +kernel

private theorem block45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,false,true] = 13200725936103264139517014651056013163596053422549321511862272 :=
  by decide +kernel

private theorem block46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,true,false] = 27364746590245457624986104282957119197412348007940947544375296 :=
  by decide +kernel

private theorem block47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true,true,true] = -28636522182696661598309760223197348141818184728377869937410048 :=
  by decide +kernel

theorem Reflected20.blockSum0Part2 :
    (flags2.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      3355323245105175141022387588543308295242210220418833317888 := by
  simp only [flags2, List.map_cons, List.map_nil,
    block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47]
  decide +kernel
