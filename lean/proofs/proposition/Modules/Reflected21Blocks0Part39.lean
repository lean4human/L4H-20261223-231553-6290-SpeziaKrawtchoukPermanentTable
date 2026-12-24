import Reflected21Data

open Reflected21

private theorem block468 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,false,false] = 901131382431657339717922675261018273048260387883959881096851765318702753382400 :=
  by decide +kernel

private theorem block469 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,false,true] = -904999644569307460978402784358173774875352521913715957924327097828628603338752 :=
  by decide +kernel

private theorem block470 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,true,false] = -871899912045614796264346111287165201516241219001532609461927395035546617118720 :=
  by decide +kernel

private theorem block471 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true,true,true] = 875778104969735952398466816701931472760891607607527272875064627410015830933504 :=
  by decide +kernel

private theorem block472 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,false,false] = 803539232624257248061921417529453299170734264172006412055997958748175121514496 :=
  by decide +kernel

private theorem block473 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,false,true] = -807465100295724241212067139525653128199323445308317573939600264971257580093440 :=
  by decide +kernel

private theorem block474 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,true,false] = -774286620488267721548976544241450069335999319411889234546122962965666038022144 :=
  by decide +kernel

private theorem block475 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false,true,true] = 778222368033594554888092113621013251362163491895283512649125297231784323317760 :=
  by decide +kernel

private theorem block476 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,false,false] = -852317233650347203252318941460674061406047525068077824739405240739975835680768 :=
  by decide +kernel

private theorem block477 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,false,true] = 856253296134537228946996404778068517602409566075092505798746159624605006823424 :=
  by decide +kernel

private theorem block478 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,true,false] = 822935411843956175079803657725748340649870878976619550511013466981126478233600 :=
  by decide +kernel

private theorem block479 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true,true,true] = -826881261377646404711167075178506057441257658850360134125023353665788754001920 :=
  by decide +kernel

theorem Reflected21.blockSum0Part39 :
    (flags39.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      10023610830671125924489565610861820108507056595800250392960107546085949440 := by
  simp only [flags39, List.map_cons, List.map_nil,
    block468, block469, block470, block471, block472, block473, block474, block475, block476, block477, block478, block479]
  decide +kernel
