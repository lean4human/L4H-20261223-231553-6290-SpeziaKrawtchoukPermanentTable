import Reflected20Data

open Reflected20

private theorem block480 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,false,false] = 3919365023261482269722367521063044895235002084592814905309601783087104 :=
  by decide +kernel

private theorem block481 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,false,true] = -3851490154020630998945397616741262377548149531961738224038911638765568 :=
  by decide +kernel

private theorem block482 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,true,false] = -4207006820663266043554856067589204074189252230093711314798116989829120 :=
  by decide +kernel

private theorem block483 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false,true,true] = 4139298447348482202385720833220853563550681466577757179404341338963968 :=
  by decide +kernel

private theorem block484 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,false,false] = -3511492930465944197747115095499022178928776482360510421300451641131008 :=
  by decide +kernel

private theorem block485 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,false,true] = 3443563968362573889062662916023223300028416153054446891922788523704320 :=
  by decide +kernel

private theorem block486 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,true,false] = 3797978920929806741262366340083923055810192810793388662916771162882048 :=
  by decide +kernel

private theorem block487 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true,true,true] = -3730217076370294129646118657550561094115982576716406972038450933399552 :=
  by decide +kernel

private theorem block488 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,false,false] = -4405949399942825216352071010943427685561079771256396288902242018263040 :=
  by decide +kernel

private theorem block489 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,false,true] = 4338168916062481427715757640158799972725459480675051941026816191365120 :=
  by decide +kernel

private theorem block490 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,true,false] = 4694716082365107317846088907882671566838807806864875060862257175986176 :=
  by decide +kernel

private theorem block491 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false,true,true] = -4627102335129539848840933464425567427296020922929993904808056145838080 :=
  by decide +kernel

private theorem block492 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,false,false] = 3994539580808692278109237561953278642107003447721494373920300093931520 :=
  by decide +kernel

private theorem block493 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,false,true] = -3926700727900560919065838165140069522424675684535513516084183710040064 :=
  by decide +kernel

private theorem block494 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,true,false] = -4282156913994486523547815029297777106451446166609192585280320616529920 :=
  by decide +kernel

private theorem block495 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true,true,true] = 4214485419137256528535136233585468733048131993342640363055405040926720 :=
  by decide +kernel

theorem Reflected20.blockSum0Part30 :
    (flags30.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -211665223060807153215627737171688122840993848832452382949376 := by
  simp only [flags30, List.map_cons, List.map_nil,
    block480, block481, block482, block483, block484, block485, block486, block487, block488, block489, block490, block491, block492, block493, block494, block495]
  decide +kernel
