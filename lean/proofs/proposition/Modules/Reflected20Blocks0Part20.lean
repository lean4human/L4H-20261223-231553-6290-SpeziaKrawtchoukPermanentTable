import Reflected20Data

open Reflected20

private theorem block320 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,false,false] = 9914332366152659146022070117746510046511449699469591001810969504514048 :=
  by decide +kernel

private theorem block321 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,false,true] = -9800501089121433021339957907762369040504947737723949352252066035138560 :=
  by decide +kernel

private theorem block322 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,true,false] = -10294309986056075983673060474064175314926556195880637294208959675105280 :=
  by decide +kernel

private theorem block323 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false,true,true] = 10180561358020747663455470447993673852029513046144492216904729296371712 :=
  by decide +kernel

private theorem block324 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,false,false] = -9230119239933398431828922357977698343664600254081385475338597365186560 :=
  by decide +kernel

private theorem block325 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,false,true] = 9116167058552411463993784274071916655260676434432387522123572501807104 :=
  by decide +kernel

private theorem block326 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,true,false] = 9608973964843926366943627784374387994486150079600453620467488220250112 :=
  by decide +kernel

private theorem block327 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true,true,true] = -9495105111778671322341393485324868773424025705865088270145241443467264 :=
  by decide +kernel

private theorem block328 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,false,false] = -10697015404012497938848794990950770482974151052358311175823662556119040 :=
  by decide +kernel

private theorem block329 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,false,true] = 10583826891398902259278066431665531129898854039567287286595071841927168 :=
  by decide +kernel

private theorem block330 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,true,false] = 11077484446348823614841160191453377231249436032254661892095477196783616 :=
  by decide +kernel

private theorem block331 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false,true,true] = -10964379014502781457481050043322596237473549946245042387802578667700224 :=
  by decide +kernel

private theorem block332 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,false,false] = 10010870201410394383223996012098958887201099770868169505237589586608128 :=
  by decide +kernel

private theorem block333 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,false,true] = -9897556578517806877625050034821427046495994761075108884423390401658880 :=
  by decide +kernel

private theorem block334 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,true,false] = -10390222012244117396037463280300830116616735577705953372418710400139264 :=
  by decide +kernel

private theorem block335 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true,true,true] = 10276992149152809452128753973034247657271814067414568963968184038195200 :=
  by decide +kernel

theorem Reflected20.blockSum0Part20 :
    (flags20.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -286108079288763342086131902171568061183864203210124358057984 := by
  simp only [flags20, List.map_cons, List.map_nil,
    block320, block321, block322, block323, block324, block325, block326, block327, block328, block329, block330, block331, block332, block333, block334, block335]
  decide +kernel
