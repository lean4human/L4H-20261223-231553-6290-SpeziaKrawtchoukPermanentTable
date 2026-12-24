import Reflected21Data

open Reflected21

private theorem block84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,true,false,false] = 913283629335848522081358096419891848610009589251339352252068835209773056 :=
  by decide +kernel

private theorem block85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,true,false,true] = -930192143850971363134279876458476864958963333316999560568218481604952064 :=
  by decide +kernel

private theorem block86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,true,true,false] = -788704560441019330825246554172230512725556641820196890121371996211118080 :=
  by decide +kernel

private theorem block87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,true,true,true] = 804189237843759740273662271596141369779056116576978261533814452073267200 :=
  by decide +kernel

private theorem block88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,false,false,false] = 249716808136794916287658534419706390993877363746671556234535393141194752 :=
  by decide +kernel

private theorem block89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,false,false,true] = -263043074830889999981142746549228621383597054505767759141019907891658752 :=
  by decide +kernel

private theorem block90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,false,true,false] = -128567582738278323069954821843882419180737533764837759127396925088727040 :=
  by decide +kernel

private theorem block91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,false,true,true] = 140487192821431718481439551696554999965670614477780449954955493344542720 :=
  by decide +kernel

private theorem block92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,true,false,false] = -609083035021525922720372937358261095106326856505483627246012832531087360 :=
  by decide +kernel

private theorem block93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,true,false,true] = 621924323357636982472656172999678551937832313176044445694608239201615872 :=
  by decide +kernel

private theorem block94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,true,true,false] = 482682122232787071912554238131158515717205217317816900470353523539705856 :=
  by decide +kernel

private theorem block95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,true,true,true] = -494135864809296772815522736060424385808620178869067907415021404943286272 :=
  by decide +kernel

theorem Reflected21.blockSum1Part7 :
    (flags7.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -1442947963722761037190807179372222160150384235722537478705611760730112 := by
  simp only [flags7, List.map_cons, List.map_nil,
    block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95]
  decide +kernel
