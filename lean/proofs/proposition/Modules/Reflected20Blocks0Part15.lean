import Reflected20Data

open Reflected20

private theorem block240 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,false,false] = 45493333879498157245793475345404276568478868728573505175736616484864 :=
  by decide +kernel

private theorem block241 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,false,true] = -44751460290513003121425446039663161049048828030027943272558868037632 :=
  by decide +kernel

private theorem block242 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,true,false] = -46875014114774905184176623862244474963438762034428461187592093696000 :=
  by decide +kernel

private theorem block243 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false,true,true] = 46128609289473957645815110413674829526417335740074324216712043429888 :=
  by decide +kernel

private theorem block244 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,false,false] = -45523008813565280096902669997007260075797431361780694583632411492352 :=
  by decide +kernel

private theorem block245 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,false,true] = 44770768431320460877468925396197415574523992782071905737357515554816 :=
  by decide +kernel

private theorem block246 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,true,false] = 46928260913149152553285717014805414786589616988885033862081342865408 :=
  by decide +kernel

private theorem block247 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true,true,true] = -46171478200993331376448919866227455691047633355584727920365510066176 :=
  by decide +kernel

private theorem block248 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,false,false] = -49584269037020430658697789285151415911341838128977441599351737548800 :=
  by decide +kernel

private theorem block249 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,false,true] = 48819615866458013419347478954501380460678450651992366994271873531904 :=
  by decide +kernel

private theorem block250 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,true,false] = 50970550358087257453814839361012404421170798182640242686323134038016 :=
  by decide +kernel

private theorem block251 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false,true,true] = -50201410566836961052135471589330003268219743273849258200862294016000 :=
  by decide +kernel

private theorem block252 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,false,false] = 49643269433146845576428773504661439880545764360735850471959323213824 :=
  by decide +kernel

private theorem block253 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,false,true] = -48868248824738838635737199571800929388270849169698962021316170874880 :=
  by decide +kernel

private theorem block254 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,true,false] = -51053056478918887227178914648212832186422362697048184954701217792000 :=
  by decide +kernel

private theorem block255 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true,true,true] = 50273538336869275658713438034486400838801251854876605540112000876544 :=
  by decide +kernel

theorem Reflected20.blockSum0Part15 :
    (flags15.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      180641483077964723165106029523618631238454160944173546471424 := by
  simp only [flags15, List.map_cons, List.map_nil,
    block240, block241, block242, block243, block244, block245, block246, block247, block248, block249, block250, block251, block252, block253, block254, block255]
  decide +kernel
