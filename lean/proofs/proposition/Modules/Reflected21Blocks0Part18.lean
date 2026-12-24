import Reflected21Data

open Reflected21

private theorem block216 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,false,false] = 1785342861467469109185356404666634171739858348008897420834206249603987144704 :=
  by decide +kernel

private theorem block217 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,false,true] = -1634410314799883468511795201037027057114955059712988987333886251471627878400 :=
  by decide +kernel

private theorem block218 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,true,false] = -1788788098914605163047791178359440229958595898709987693514028705471889670144 :=
  by decide +kernel

private theorem block219 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false,true,true] = 1637287196928813422004146243139793852605712586060619453579864826197873524736 :=
  by decide +kernel

private theorem block220 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,false,false] = -1520212796314975668491713858894741158759532059029715955252962026726872842240 :=
  by decide +kernel

private theorem block221 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,false,true] = 1368891499713744237231357505426113872233285496182120771323814386443873157120 :=
  by decide +kernel

private theorem block222 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,true,false] = 1522705162247556340151293791077130558628922294001071149118046174644545781760 :=
  by decide +kernel

private theorem block223 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true,true,true] = -1370816472715262418427752385336567460543838911358833779375523819495482195968 :=
  by decide +kernel

private theorem block224 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,false,false] = -4981217599701028036059870702888714595664148977536551220893394316224049971200 :=
  by decide +kernel

private theorem block225 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,false,true] = 4826972346225108797967132145962395029491042662155118709127475241774345093120 :=
  by decide +kernel

private theorem block226 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,true,false] = 4952283210591259201715812852660984933055437421176808041259946358918348800000 :=
  by decide +kernel

private theorem block227 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false,true,true] = -4797416840947942268934562337175646907850100724347511561940384274712541265920 :=
  by decide +kernel

theorem Reflected21.blockSum0Part18 :
    (flags18.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      620153780254084781613279240915007863087176889046346933173843480509677568 := by
  simp only [flags18, List.map_cons, List.map_nil,
    block216, block217, block218, block219, block220, block221, block222, block223, block224, block225, block226, block227]
  decide +kernel
