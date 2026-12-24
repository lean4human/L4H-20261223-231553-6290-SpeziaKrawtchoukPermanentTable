import Reflected21Data

open Reflected21

private theorem block396 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,false,false] = 46868848301750715277951345259508094203657268081550451683216600266134603694080 :=
  by decide +kernel

private theorem block397 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,false,true] = -43507267166255432448861085600561972150214278602154358421050784195302286950400 :=
  by decide +kernel

private theorem block398 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,true,false] = -74058759605265401932104433007152885265529508999132437271186376147800518819840 :=
  by decide +kernel

private theorem block399 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true,true,true] = 70717438960399457226082319606661285072312010498205932641234629129412871716864 :=
  by decide +kernel

private theorem block400 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,false,false] = 175720606452614918843753753159370377693929637284808404623641055625469050748928 :=
  by decide +kernel

private theorem block401 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,false,true] = -178877758747095697347310560820807651399207521223072946529819031226441621569536 :=
  by decide +kernel

private theorem block402 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,true,false] = -148772830174537753788621579173716929175489715679233095504729079148268864143360 :=
  by decide +kernel

private theorem block403 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false,true,true] = 151911833864877402759311357302487303201530853641050785877327712091684600807424 :=
  by decide +kernel

private theorem block404 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,false,false] = -217466288253053718266113133361853766953122165878106423068589303701888361824256 :=
  by decide +kernel

private theorem block405 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,false,true] = 220685834244221842264068013261316777872754091077310838876028524166341554339840 :=
  by decide +kernel

private theorem block406 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,true,false] = 190391259747721782867179326067791201055909339168444268924009773622775032840192 :=
  by decide +kernel

private theorem block407 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true,true,true] = -193592574571887056727962370261259500555277043794096948870387156572790849536000 :=
  by decide +kernel

theorem Reflected21.blockSum0Part33 :
    (flags33.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      20343053491058727372952431782333601252965575574472959696563909325211303936 := by
  simp only [flags33, List.map_cons, List.map_nil,
    block396, block397, block398, block399, block400, block401, block402, block403, block404, block405, block406, block407]
  decide +kernel
