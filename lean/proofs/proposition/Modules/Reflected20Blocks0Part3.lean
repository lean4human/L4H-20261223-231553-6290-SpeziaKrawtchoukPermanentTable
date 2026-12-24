import Reflected20Data

open Reflected20

private theorem block48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,false,false] = 69787182424052160199411157433224277138507239536035359411404800 :=
  by decide +kernel

private theorem block49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,false,true] = -65279891774703137051431463611903579356610066109554356167639040 :=
  by decide +kernel

private theorem block50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,true,false] = -73582554504181994778719198930627427419692540628915789815087104 :=
  by decide +kernel

private theorem block51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false,true,true] = 68819987128774016684014943334285901450686895911113489414881280 :=
  by decide +kernel

private theorem block52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,false,false] = -75631760257031900821152828074869345731072350400912138027663360 :=
  by decide +kernel

private theorem block53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,false,true] = 71260685808394123286427058584357469999297983547117884307144704 :=
  by decide +kernel

private theorem block54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,true,false] = 80554184985029247546660573713012333447945720781831293361979392 :=
  by decide +kernel

private theorem block55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true,true,true] = -75954929063742959311518152545127191738048205800527351395647488 :=
  by decide +kernel

private theorem block56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,false,false] = -57735988526729704617195595184714931456510258403978430694555648 :=
  by decide +kernel

private theorem block57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,false,true] = 54858014507851006938888776238621412829191151935399681547304960 :=
  by decide +kernel

private theorem block58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,true,false] = 64677645812124482626801806083266828425354832743996803870883840 :=
  by decide +kernel

private theorem block59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false,true,true] = -61455375781074064888583281974190042296212887634481874332549120 :=
  by decide +kernel

private theorem block60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,false,false] = 62443764077275562731099728184092228004001093526963822306263040 :=
  by decide +kernel

private theorem block61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,false,true] = -59478306730041978193006267100533768413371095864392918188949504 :=
  by decide +kernel

private theorem block62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,true,false] = -70334595545380287100616975237514316425746954700633524844625920 :=
  by decide +kernel

private theorem block63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true,true,true] = 67049548799819744163722754813267252899447932587668710442926080 :=
  by decide +kernel

theorem Reflected20.blockSum0Part3 :
    (flags3.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd)).sum =
      -2388639565682585196964275352898642831508973269338803929088 := by
  simp only [flags3, List.map_cons, List.map_nil,
    block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63]
  decide +kernel
