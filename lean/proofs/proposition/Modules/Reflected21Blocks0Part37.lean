import Reflected21Data

open Reflected21

private theorem block444 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,false,false] = -324005803220771335968910218743023303951746295537145459732835652057292561448960 :=
  by decide +kernel

private theorem block445 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,false,true] = 326277720377091697691667008498878845108310979883232074714257812691145512189952 :=
  by decide +kernel

private theorem block446 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,true,false] = 296753513926438960381037067064007983916445082171552079998119776007774495834112 :=
  by decide +kernel

private theorem block447 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true,true,true] = -299007350037570705085191703600861241609462974604433875271656647456044991119360 :=
  by decide +kernel

private theorem block448 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,false,false] = 627357041674669255261102021156211718366046750644978365800938105165483029299200 :=
  by decide +kernel

private theorem block449 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,false,true] = -631799768458985363039382865847156439987909294553295414247677768913437516103680 :=
  by decide +kernel

private theorem block450 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,true,false] = -597255778409470569163094800559170640165419783850498640546879590540561847681024 :=
  by decide +kernel

private theorem block451 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false,true,true] = 601706828499473805645048005369130455228482221962435639870715297968885141078016 :=
  by decide +kernel

private theorem block452 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,false,false] = -678833605381577788283064412226800019798338744411938721399358561404781722599424 :=
  by decide +kernel

private theorem block453 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,false,true] = 683288544860284670670193862022199229264641508117278769075274973621750314565632 :=
  by decide +kernel

private theorem block454 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,true,false] = 648600646437734763645213361003308147697998176983604703473615104153799985463296 :=
  by decide +kernel

private theorem block455 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true,true,true] = -653063816616196309318812270061111807409888306493974685745713544976418000076800 :=
  by decide +kernel

theorem Reflected21.blockSum0Part37 :
    (flags37.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      18173651121082435805054075612926659159320311794835988799304260301839400960 := by
  simp only [flags37, List.map_cons, List.map_nil,
    block444, block445, block446, block447, block448, block449, block450, block451, block452, block453, block454, block455]
  decide +kernel
