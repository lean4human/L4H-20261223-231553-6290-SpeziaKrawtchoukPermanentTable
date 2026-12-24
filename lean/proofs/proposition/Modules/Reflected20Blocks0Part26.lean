import Reflected20Data

open Reflected20

private theorem block416 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,false,false] = -7046814688306228587733547387007203427277497335443854506929119842795520 :=
  by decide +kernel

private theorem block417 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,false,true] = 7009265225773130279846484927978475270809215823140451210015424326402048 :=
  by decide +kernel

private theorem block418 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,true,false] = 7198978308528237554119010364063201457945247496367715963896682696933376 :=
  by decide +kernel

private theorem block419 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false,true,true] = -7161784167044235486580764444797923354299282803988766903482903139713024 :=
  by decide +kernel

private theorem block420 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,false,false] = 6710724528764500856372991925957894191209917996119101881898255870066688 :=
  by decide +kernel

private theorem block421 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,false,true] = -6673376567695221578964257516631534466202578086604178050904168029224960 :=
  by decide +kernel

private theorem block422 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,true,false] = -6861893123010559483904431157996135468140646416414607638924172212568064 :=
  by decide +kernel

private theorem block423 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true,true,true] = 6824901014426822010467596603964314027009249882874161229109093986205696 :=
  by decide +kernel

private theorem block424 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,false,false] = 7505393919370194086299745171637599584605595781177049058832655902048256 :=
  by decide +kernel

private theorem block425 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,false,true] = -7467437705359383154294872094829915713484023011356551198361138780700672 :=
  by decide +kernel

private theorem block426 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,true,false] = -7659848263321659791547862439662414166279422953342408038790166883598336 :=
  by decide +kernel

private theorem block427 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false,true,true] = 7622247657550303857435717034730705922754058465905446091633043963904000 :=
  by decide +kernel

private theorem block428 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,false,false] = -7162180369722091019275569269025177290395157006981876823389711684861952 :=
  by decide +kernel

private theorem block429 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,false,true] = 7124421339088338948026534268970286295402441289447578354833396852588544 :=
  by decide +kernel

private theorem block430 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,true,false] = 7315645653095609173167327533445743303432836927250684618283823021424640 :=
  by decide +kernel

private theorem block431 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true,true,true] = -7278242761899780478478680058623704731217155268231963440364463262269440 :=
  by decide +kernel

theorem Reflected20.blockSum0Part26 :
    (flags26.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      237977184955423462174211435872800779917981807356532783841280 := by
  simp only [flags26, List.map_cons, List.map_nil,
    block416, block417, block418, block419, block420, block421, block422, block423, block424, block425, block426, block427, block428, block429, block430, block431]
  decide +kernel
