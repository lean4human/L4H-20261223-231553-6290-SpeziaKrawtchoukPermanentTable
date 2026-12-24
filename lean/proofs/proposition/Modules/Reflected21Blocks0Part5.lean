import Reflected21Data

open Reflected21

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,false,false] = 396710504982223891707511854580126558296982607493790426003525462917120 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,false,true] = -439473478557689935682350149911524598496736898745198627260482600304640 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,true,false] = -371874237185582116460053159551295795776989156012049597003117600178176 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,true,true] = 412586439833065348707378717257829397389351129834545300299594592157696 :=
  by decide +kernel

private theorem block64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,false,false] = 300300426346084894032324915642500286919898783947946920164110215491354624 :=
  by decide +kernel

private theorem block65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,false,true] = -305930162840116485949682169904999853434998316212732978802766568054849536 :=
  by decide +kernel

private theorem block66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,true,false] = -161480298154199928113958217348806803860091192359623585180722286034944000 :=
  by decide +kernel

private theorem block67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false,true,true] = 165987498284337706665491949633779780937458232513080875723880844333416448 :=
  by decide +kernel

private theorem block68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,false,false] = -705750441914959566240708628962903833011503024948187702101560659235831808 :=
  by decide +kernel

private theorem block69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,false,true] = 710633575942543254521425771927381809107927875907927834410877210528317440 :=
  by decide +kernel

private theorem block70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,true,false] = 562054966103265110775776369682336524252646918894730978110583897388482560 :=
  by decide +kernel

private theorem block71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true,true,true] = -565834289349515283483964409612632699834427625073151019586439379513507840 :=
  by decide +kernel

theorem Reflected21.blockSum0Part5 :
    (flags5.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -20776353488280605021931680969653361675739647437589759997205242970112 := by
  simp only [flags5, List.map_cons, List.map_nil,
    block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71]
  decide +kernel
