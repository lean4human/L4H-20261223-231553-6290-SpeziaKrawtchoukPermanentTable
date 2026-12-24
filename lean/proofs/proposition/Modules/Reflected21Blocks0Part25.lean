import Reflected21Data

open Reflected21

private theorem block300 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,false,false] = -48009580769751472035447879976249067914390843799639105272292921135582869979136 :=
  by decide +kernel

private theorem block301 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,false,true] = 64976462405677966443302889353530672358806966180841334845432018191172839145472 :=
  by decide +kernel

private theorem block302 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,true,false] = -10414901876070810795900191928069075613065702665708020331265700568893614981120 :=
  by decide +kernel

private theorem block303 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true,true,true] = -6509533607636276435842696444526881346423610513080043828461831515421175447552 :=
  by decide +kernel

private theorem block304 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,false,false] = 511702343058957917172576631327373140417713373574762399186423756583694919270400 :=
  by decide +kernel

private theorem block305 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,false,true] = -527901080156095173433690971848861805195901726054865458920361970743480764334080 :=
  by decide +kernel

private theorem block306 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,true,false] = -453868431127835521517737663886797592029986729024337297112833575349617363517440 :=
  by decide +kernel

private theorem block307 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false,true,true] = 470027466541134480578625663568512453288820349216386170616263747626282703126528 :=
  by decide +kernel

private theorem block308 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,false,false] = -612918353424735525190025463357871929112233819042829796559130043244460118114304 :=
  by decide +kernel

private theorem block309 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,false,true] = 629175336105767949111262780177796787359638052507056808365918088076360375336960 :=
  by decide +kernel

private theorem block310 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,true,false] = 554894589169402072073162557106712366387926948120998750318290535823754815078400 :=
  by decide +kernel

private theorem block311 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true,true,true] = -571111782564277216199002744823008130688976940899587054877032600423030826467328 :=
  by decide +kernel

theorem Reflected21.blockSum0Part25 :
    (flags25.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      42533754538389771282909268540937911926317599998686430949503320778919116800 := by
  simp only [flags25, List.map_cons, List.map_nil,
    block300, block301, block302, block303, block304, block305, block306, block307, block308, block309, block310, block311]
  decide +kernel
