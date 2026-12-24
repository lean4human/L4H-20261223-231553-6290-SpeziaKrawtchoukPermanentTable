import Reflected20Data

open Reflected20

private theorem block96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,false,false] = 16300177258708414859511259771194776528747322584000069593831833600 :=
  by decide +kernel

private theorem block97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,false,true] = -16212397488733497003928258870879232858565371730551627631065825280 :=
  by decide +kernel

private theorem block98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,true,false] = -16648058879057404041774905094919355025951916064322187591585628160 :=
  by decide +kernel

private theorem block99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false,true,true] = 16563103702775206676524302482885554649086551969094514724940283904 :=
  by decide +kernel

private theorem block100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,false,false] = -17153772618531455082425668486056467816124629768168158727875067904 :=
  by decide +kernel

private theorem block101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,false,true] = 17052721302064745797875840137335303937892265313615194892298878976 :=
  by decide +kernel

private theorem block102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,true,false] = 17517219919364030542996418793369960838436339508899795812319494144 :=
  by decide +kernel

private theorem block103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true,true,true] = -17418896559834465972344780876140128500265331968945295053167788032 :=
  by decide +kernel

private theorem block104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,false,false] = -21292385951515074906974724083910998837513069479157527771286077440 :=
  by decide +kernel

private theorem block105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,false,true] = 21183269376240941862917498179333018801307616669204769863584710656 :=
  by decide +kernel

private theorem block106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,true,false] = 21697362338129875755881771239933885412769992454932856498435391488 :=
  by decide +kernel

private theorem block107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false,true,true] = -21590750309219636076914759480486148767269255073604482211979984896 :=
  by decide +kernel

private theorem block108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,false,false] = 22135300933392845417259367723154911283513735889726746792344682496 :=
  by decide +kernel

private theorem block109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,false,true] = -22011770720813512080841726851867424010055468587570928635955118080 :=
  by decide +kernel

private theorem block110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,true,false] = -22555430838442533111043245349509387961279898240991849520532815872 :=
  by decide +kernel

private theorem block111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true,true,true] = 22434317324527589810010836687022395037513211324015841404879110144 :=
  by decide +kernel

theorem Reflected20.blockSum0Part6 :
    (flags6.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      8789056072446729225920460662712242094800177732439186079744 := by
  simp only [flags6, List.map_cons, List.map_nil,
    block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107, block108, block109, block110, block111]
  decide +kernel
