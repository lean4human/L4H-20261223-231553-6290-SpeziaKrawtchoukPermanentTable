import Reflected20Data

open Reflected20

private theorem block224 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,false,false] = -65339108527997006237073500733117715066939420079829753455568085843968 :=
  by decide +kernel

private theorem block225 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,false,true] = 64504055175695941912664559907892702134543760981142217852660784037888 :=
  by decide +kernel

private theorem block226 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,true,false] = 67051662169782966386901312987281834220737640186084032180745412804608 :=
  by decide +kernel

private theorem block227 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,true,true] = -66212059045022606851326978000198891653057258886970825450178400485376 :=
  by decide +kernel

private theorem block228 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,false,false] = 65007194494289744443073382110799135081300324217904659243683060645888 :=
  by decide +kernel

private theorem block229 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,false,true] = -64161947310921816438534958955652596296481818557496414034693556535296 :=
  by decide +kernel

private theorem block230 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,true,false] = -66743069489418985008674326070422484712929990672075149695507209650176 :=
  by decide +kernel

private theorem block231 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true,true,true] = 65893261717974276249918899844928519428001048872945414585313677803520 :=
  by decide +kernel

private theorem block232 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,false,false] = 70047438899350849458100249660429093122848513372990903007366164250624 :=
  by decide +kernel

private theorem block233 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,false,true] = -69189646483661132961825976838545702831689083652102879276232668610560 :=
  by decide +kernel

private theorem block234 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,true,false] = -71762517304055279265488205669627722648750936058726402670607644753920 :=
  by decide +kernel

private theorem block235 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false,true,true] = 70900218380072338431262528129763144539582388003146358109053707616256 :=
  by decide +kernel

private theorem block236 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,false,false] = -69748764577113327937263310139933117530344324499044301549948140257280 :=
  by decide +kernel

private theorem block237 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,false,true] = 68880780071520002845289200102462103444072343865645350396633922142208 :=
  by decide +kernel

private theorem block238 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,true,false] = 71487099672131914995205074969456800618000125521099890798425723109376 :=
  by decide +kernel

private theorem block239 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true,true,true] = -70614598022797147760450222475947119834947797256889648662233663668224 :=
  by decide +kernel

theorem Reflected20.blockSum0Part14 :
    (flags14.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -180169267738222271170432017986054484642176548621086917394432 := by
  simp only [flags14, List.map_cons, List.map_nil,
    block224, block225, block226, block227, block228, block229, block230, block231, block232, block233, block234, block235, block236, block237, block238, block239]
  decide +kernel
