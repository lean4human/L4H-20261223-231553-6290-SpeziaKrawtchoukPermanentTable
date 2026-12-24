import Reflected21Data

open Reflected21

private theorem block96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,false,false] = 176773322859782803754628631760087678530905987854396717581452011097817088 :=
  by decide +kernel

private theorem block97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,false,true] = -190588309973312808821013201744463221902966332880959720268216156804874240 :=
  by decide +kernel

private theorem block98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,true,false] = -251113365617845781491562313572734335791184588409269477307865004156911616 :=
  by decide +kernel

private theorem block99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,true,true] = 265497417246963753066330895442073789144141480173136646733251433749020672 :=
  by decide +kernel

private theorem block100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,false,false] = -5736155254516369629431037094891105106584546269387671575616111417229312 :=
  by decide +kernel

private theorem block101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,false,true] = 20389140380256879052444844706125084218837789987464391249542881923301376 :=
  by decide +kernel

private theorem block102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,true,false] = 83590297739887173352300691796579196684315309051522142032928523618877440 :=
  by decide +kernel

private theorem block103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,true,true] = -98795422591893310029778638706767361153302159662984985712676487466844160 :=
  by decide +kernel

private theorem block104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,false,false] = -247936789529113231623036601126066418315784134277421862113412256186236928 :=
  by decide +kernel

private theorem block105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,false,true] = 265077659198400344966675564263527093994962468086171968126717541014831104 :=
  by decide +kernel

private theorem block106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,true,false] = 324941895499630073594217135339358598805039991625128715697074833937399808 :=
  by decide +kernel

private theorem block107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,true,true] = -342622659065873933789566087425709570654310528712144504758664283488780288 :=
  by decide +kernel

theorem Reflected21.blockSum0Part8 :
    (flags8.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -522969107634407597790116362880571545929263434347640315483074179629056 := by
  simp only [flags8, List.map_cons, List.map_nil,
    block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107]
  decide +kernel
