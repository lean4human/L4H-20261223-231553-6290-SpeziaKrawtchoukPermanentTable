import Reflected21Data

open Reflected21

private theorem block72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,false,false] = 14870498171430896516738245663144409734595399793980998210605358323335168 :=
  by decide +kernel

private theorem block73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,false,true] = -12903306536574958990367908253580899021469192055435238658633699774431232 :=
  by decide +kernel

private theorem block74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,true,false] = -155292910541679810328739707922819153051734855333803386175561484877168640 :=
  by decide +kernel

private theorem block75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false,true,true] = 154417127359727308348536652919334376315857546991182261732381820893265920 :=
  by decide +kernel

private theorem block76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,false,false] = 370533908702649105483638065828539253807062645995808236386609437748494336 :=
  by decide +kernel

private theorem block77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,false,true] = -371823663117161187830646882851212679081198336779063452987481605248385024 :=
  by decide +kernel

private theorem block78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,true,false] = -225382586568599370441047126839247656798294454907363420209084300846432256 :=
  by decide +kernel

private theorem block79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true,true,true] = 225600321822883913491710291635907601024760292695917197511909468413100032 :=
  by decide +kernel

private theorem block80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,false,false] = -312465658456515314319549405893263266915319618053266608526940651179212800 :=
  by decide +kernel

private theorem block81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,false,true] = 326443962421321803511761778363567991124062026021796880020043543355588608 :=
  by decide +kernel

private theorem block82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,true,false] = 202368219367534770690603317218695787397003810441755746510102929835294720 :=
  by decide +kernel

private theorem block83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false,true,true] = -214963283913379382702424517101092590446202411197050343241955081573105664 :=
  by decide +kernel

theorem Reflected21.blockSum0Part6 :
    (flags6.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      1402628711637773430212802767973174089122853614458870571995735070343168 := by
  simp only [flags6, List.map_cons, List.map_nil,
    block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83]
  decide +kernel
