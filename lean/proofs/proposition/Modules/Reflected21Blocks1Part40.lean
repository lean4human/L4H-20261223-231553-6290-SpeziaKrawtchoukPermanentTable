import Reflected21Data

open Reflected21

private theorem block480 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,false,false,false] = -666779360169472416886753154357638536158549340504139741123382238803133456187392 :=
  by decide +kernel

private theorem block481 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,false,false,true] = 671202873346173460368057795653935229669921052198638463033534858818539204116480 :=
  by decide +kernel

private theorem block482 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,false,true,false] = 635310685116648025720361668497822349522344543198210200792371737255514912849920 :=
  by decide +kernel

private theorem block483 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,false,true,true] = -639741349969620187668259902282634886748173437052760682120947214408430018101248 :=
  by decide +kernel

private theorem block484 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,true,false,false] = 718188332881381678307677561455743737697007943973306373747718771636829864067072 :=
  by decide +kernel

private theorem block485 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,true,false,true] = -722628263277332924414722330234757431286141227707573704353384444796718028947456 :=
  by decide +kernel

private theorem block486 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,true,true,false] = -686592976019038920468213778240526719194478741093060258783398297875085810204672 :=
  by decide +kernel

private theorem block487 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,true,true,true] = 691039963991479405434293792487729667575003416092144943319680719279089600430080 :=
  by decide +kernel

private theorem block488 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,false,false,false] = 623500680876270972002035985722986094820684067096803968044731227424309045624832 :=
  by decide +kernel

private theorem block489 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,false,false,true] = -627980671630895732925261972385338395863411398693999443216031858951182509670400 :=
  by decide +kernel

private theorem block490 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,false,true,false] = -591841321048730776920231868225106340017800923490848672038385915417091343646720 :=
  by decide +kernel

private theorem block491 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,false,true,true] = 596328312881115377277886248838837641743494923818024181293757647246912057769984 :=
  by decide +kernel

theorem Reflected21.blockSum1Part40 :
    (flags40.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      6906977977959826870046931052411759900877834745628596264991409553518100480 := by
  simp only [flags40, List.map_cons, List.map_nil,
    block480, block481, block482, block483, block484, block485, block486, block487, block488, block489, block490, block491]
  decide +kernel
