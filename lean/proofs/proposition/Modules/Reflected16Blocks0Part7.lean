import Reflected16Data

open Reflected16

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false] = -58080957219062700467364473372834823631360 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true] = 57722600523470067746120235818095266188800 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false] = 57846533909950639976212083885632161418752 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true] = -57485783065000102389017982530776326246912 :=
  by decide +kernel

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false] = 59012487481818363708951672177124645965312 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true] = -58637650614402731170424668295076653208064 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false] = -58799748961754687582139335751727752614400 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true] = 58422531878318248530871369591127067840000 :=
  by decide +kernel

theorem Reflected16.blockSum0Part7 :
    (flags7.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      13933337098353208901521563585712128 := by
  simp only [flags7, List.map_cons, List.map_nil,
    block56, block57, block58, block59, block60, block61, block62, block63]
  decide +kernel
