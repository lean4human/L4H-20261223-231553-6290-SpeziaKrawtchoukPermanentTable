import Reflected20Data

open Reflected20

private theorem block160 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,false,false] = 83150225841924751705759002588620967259211892104514327703046596853760 :=
  by decide +kernel

private theorem block161 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,false,true] = -82236019682724316646880703522753777045524802360823630192401818058752 :=
  by decide +kernel

private theorem block162 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,true,false] = -86205729484398711082133134544565853625483093441184759285900688490496 :=
  by decide +kernel

private theorem block163 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false,true,true] = 85288963886992905427068006693581834054929390495689355280184728616960 :=
  by decide +kernel

private theorem block164 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,false,false] = -82417537415448109770227364165121144188951653374961638968006040092672 :=
  by decide +kernel

private theorem block165 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,false,true] = 81489818224551383587624877723720623583348365582659069409231519088640 :=
  by decide +kernel

private theorem block166 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,true,false] = 85473166161583099190249030096268898868913496690506026559444269137920 :=
  by decide +kernel

private theorem block167 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true,true,true] = -84542888077513516089454729999850787396561912661670735860188655386624 :=
  by decide +kernel

private theorem block168 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,false,false] = -93073534646829883970301760901951235199397214683413148015426952757248 :=
  by decide +kernel

private theorem block169 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,false,true] = 92130564926068904455548959753918829935794830795662159519849474162688 :=
  by decide +kernel

private theorem block170 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,true,false] = 96156744405749688529677727331929668746519700989649648797374249697280 :=
  by decide +kernel

private theorem block171 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false,true,true] = -95211239143465804332359799960145604020056769100393135499522066087936 :=
  by decide +kernel

private theorem block172 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,false,false] = 92308318249822599763755414095718361908905588335295675632030693982208 :=
  by decide +kernel

private theorem block173 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,false,true] = -91351851347915291173092790289877002604098435858591551174580247724032 :=
  by decide +kernel

private theorem block174 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,true,false] = -95391499577062687223731396796053704363170667632266345888617401942016 :=
  by decide +kernel

private theorem block175 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true,true,true] = 94432497844651262613900750218326528337056232446369741601917177430016 :=
  by decide +kernel

theorem Reflected20.blockSum0Part10 :
    (flags10.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      165986274985402088321766604251434948327041059618434838429696 := by
  simp only [flags10, List.map_cons, List.map_nil,
    block160, block161, block162, block163, block164, block165, block166, block167, block168, block169, block170, block171, block172, block173, block174, block175]
  decide +kernel
