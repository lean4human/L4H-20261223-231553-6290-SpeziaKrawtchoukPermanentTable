import Reflected20Data

open Reflected20

private theorem block208 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,false,false] = -18292358641310449958684594482197478011435488426615655009836291063808 :=
  by decide +kernel

private theorem block209 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,false,true] = 17776320380284832088781940851113324146627776096197063343739775221760 :=
  by decide +kernel

private theorem block210 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,true,false] = 19406313271152419598928297767791933055300364175480092322384301785088 :=
  by decide +kernel

private theorem block211 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false,true,true] = -18885883608387402714231257727860089024510520690766275230515698073600 :=
  by decide +kernel

private theorem block212 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,false,false] = 18707269748342651183389575788170803072244802845812401722591132254208 :=
  by decide +kernel

private theorem block213 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,false,true] = -18181183290465893696877999819819262076432574780570078481360764272640 :=
  by decide +kernel

private theorem block214 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,true,false] = -19845952634341868508560244485351860080738378523701631385569465466880 :=
  by decide +kernel

private theorem block215 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true,true,true] = 19315463005212409134312569857075601158570074646592663261969532321792 :=
  by decide +kernel

private theorem block216 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,false,false] = 21354030009258981520911616225062481825892450865285571922043617673216 :=
  by decide +kernel

private theorem block217 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,false,true] = -20813710821161438566641074166826291921940267798608548199737317130240 :=
  by decide +kernel

private theorem block218 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,true,false] = -22474311664695503401630340764075407413079143038069956937685749727232 :=
  by decide +kernel

private theorem block219 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,true,true] = 21929648905664904730579859740237635528896074387364800635009767571456 :=
  by decide +kernel

private theorem block220 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,false,false] = -21792980355502768243328646681064571483214611721630039430189327319040 :=
  by decide +kernel

private theorem block221 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,false,true] = 21242612341758687627255407266101223414186240768046418528000729415680 :=
  by decide +kernel

private theorem block222 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,true,false] = 22937925703625458753761718232895616013377160392936106728529854464000 :=
  by decide +kernel

private theorem block223 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,true,true] = -22383202533283293388458513902379332692410259901634594570137071779840 :=
  by decide +kernel

theorem Reflected20.blockSum0Part13 :
    (flags13.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -183848273840491686301125674488666300703881660780762974126080 := by
  simp only [flags13, List.map_cons, List.map_nil,
    block208, block209, block210, block211, block212, block213, block214, block215, block216, block217, block218, block219, block220, block221, block222, block223]
  decide +kernel
