import Reflected21Data

open Reflected21

private theorem block96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,false,false,false] = 79101198837473995805298596387157117352463600916935080311317844042186752 :=
  by decide +kernel

private theorem block97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,false,false,true] = -91522867317151858475174117600256612057278648828481407390468456696512512 :=
  by decide +kernel

private theorem block98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,false,true,false] = -157977694023546431389047438947015918842736832233625333547746753635155968 :=
  by decide +kernel

private theorem block99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,false,true,true] = 170988732468082191982906224799789270705755538906510942932295685121245184 :=
  by decide +kernel

private theorem block100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,true,false,false] = 111572480922537948687866952908853367889255239700927726965311704848662528 :=
  by decide +kernel

private theorem block101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,true,false,true] = -98242555404013347515434710661047954742402501107805094701449225487515648 :=
  by decide +kernel

private theorem block102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,true,true,false] = -29034909785980996172998990139800690433312574351723003444393090786263040 :=
  by decide +kernel

private theorem block103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,true,true,true] = 15132285599456018936180678601869783502399938000696062542951178599137280 :=
  by decide +kernel

private theorem block104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,false,false,false] = -159031463538043913314683304729550539605063748911926081771020293481955328 :=
  by decide +kernel

private theorem block105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,false,false,true] = 174927761703240634989183249945741219453252769570615097381835156983119872 :=
  by decide +kernel

private theorem block106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,false,true,false] = 240418285240595538214726184982295113858223357989946351095623858629115904 :=
  by decide +kernel

private theorem block107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,false,true,true] = -256872071717054587604533980968977337202594969325163868811931800188223488 :=
  by decide +kernel

theorem Reflected21.blockSum1Part8 :
    (flags8.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      -540817014404805855710655420943180122038829673093528437674192052158464 := by
  simp only [flags8, List.map_cons, List.map_nil,
    block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107]
  decide +kernel
