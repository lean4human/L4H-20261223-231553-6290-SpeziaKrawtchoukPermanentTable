import Reflected20Data

open Reflected20

private theorem block192 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,false,false] = 35064917990079439061689162649611164802485688410651206219533910016000 :=
  by decide +kernel

private theorem block193 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,false,true] = -34454633705481262203604731940976218533048239642107593574186613735424 :=
  by decide +kernel

private theorem block194 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,true,false] = -36519546112186871226643058715323376681799334966270360073042489507840 :=
  by decide +kernel

private theorem block195 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false,true,true] = 35904845383739891611241144184284807094634855508476121088897564278784 :=
  by decide +kernel

private theorem block196 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,false,false] = -35106518441453543679936512900772259234983431463128486111805293199360 :=
  by decide +kernel

private theorem block197 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,false,true] = 34486362195103695020363102380428287374930032155757546891609894813696 :=
  by decide +kernel

private theorem block198 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,true,false] = 36585644572531057879954500725507416578912610396722971376040116486144 :=
  by decide +kernel

private theorem block199 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true,true,true] = -35961060379460294802801345654501382497676255524522092845042470223872 :=
  by decide +kernel

private theorem block200 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,false,false] = -38772800445256095589371088979363538326726411489626939133600842383360 :=
  by decide +kernel

private theorem block201 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,false,true] = 38138247230844041185420727398732497131350513219914258267623858896896 :=
  by decide +kernel

private theorem block202 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,true,false] = 40231663504862732369393882610446588903489462861679872900741807996928 :=
  by decide +kernel

private theorem block203 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false,true,true] = -39592740334317956565566041541752463254530502043798509145629132849152 :=
  by decide +kernel

private theorem block204 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,false,false] = 38842397316323095248857591440075791262945624773360114384732061433856 :=
  by decide +kernel

private theorem block205 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,false,true] = -38197973897587877334684053023850493942334073251032628667002996654080 :=
  by decide +kernel

private theorem block206 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,true,false] = -40325695293510940547272505053154202121075303745694896184533698215936 :=
  by decide +kernel

private theorem block207 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true,true,true] = 39676890599179577636530048874428331088727557561250652048965263949824 :=
  by decide +kernel

theorem Reflected20.blockSum0Part12 :
    (flags12.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      183408688063570822453820949645302792761631237443300941103104 := by
  simp only [flags12, List.map_cons, List.map_nil,
    block192, block193, block194, block195, block196, block197, block198, block199, block200, block201, block202, block203, block204, block205, block206, block207]
  decide +kernel
