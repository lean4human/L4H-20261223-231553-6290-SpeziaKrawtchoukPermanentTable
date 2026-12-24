import Reflected20Data

open Reflected20

private theorem block176 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,false,false] = -42920875551815117071332806636144134319192967797712317520097604272128 :=
  by decide +kernel

private theorem block177 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,false,true] = 42171616012868675873004792851067375063341327788942733238324751761408 :=
  by decide +kernel

private theorem block178 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,true,false] = 45413929943970375498642753334907169752253499127814486783518583029760 :=
  by decide +kernel

private theorem block179 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false,true,true] = -44662152164746710240590554337510990776191731167025010051850625351680 :=
  by decide +kernel

private theorem block180 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,false,false] = 42879349395284366795251359221536576986970285935663545360410201817088 :=
  by decide +kernel

private theorem block181 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,false,true] = -42116463689948016334736248878593732863677948496157624220083281723392 :=
  by decide +kernel

private theorem block182 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,true,false] = -45372945833565610889011111144922500912000774511162818570533407293440 :=
  by decide +kernel

private theorem block183 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true,true,true] = 44607542174388173042049327779043362655015283054797608057002763747328 :=
  by decide +kernel

private theorem block184 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,false,false] = 51704422357925651688320575395274401455386536264722009387146741284864 :=
  by decide +kernel

private theorem block185 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,false,true] = -50926224919752856014892816391529111135493491323606386850374921224192 :=
  by decide +kernel

private theorem block186 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,true,false] = -54227316720577029319588753058794948740067200405438277238898378670080 :=
  by decide +kernel

private theorem block187 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false,true,true] = 53446626380438369295340672325200715228578549172834700174256301408256 :=
  by decide +kernel

private theorem block188 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,false,false] = -51626574398580049612580502193200562296634682333910644063679987843072 :=
  by decide +kernel

private theorem block189 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,false,true] = 50834763869640825795185674904017732110194990731571436724265183870976 :=
  by decide +kernel

private theorem block190 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,true,false] = 54149856348278853061235489847378932151093077662047086834608836182016 :=
  by decide +kernel

private theorem block191 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true,true,true] = -53355553370506923649543538146474477064186537449809617437465553928192 :=
  by decide +kernel

theorem Reflected20.blockSum0Part11 :
    (flags11.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -166697022083245685128744192704611783746429089393450397204480 := by
  simp only [flags11, List.map_cons, List.map_nil,
    block176, block177, block178, block179, block180, block181, block182, block183, block184, block185, block186, block187, block188, block189, block190, block191]
  decide +kernel
