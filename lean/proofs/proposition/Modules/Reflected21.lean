import Target
import SplitFactored

private def rowIndex (i : Fin 21) : Fin 21 :=
  ([10,0,20,1,19,2,18,3,17,4,16,5,15,6,14,7,13,8,12,9,11] : List (Fin 21)).get (Fin.cast (by rfl) i)
private def colIndex (i : Fin 21) : Fin 21 :=
  ([0,2,4,6,8,10,12,14,16,18,20,1,3,5,7,9,11,13,15,17,19] : List (Fin 21)).get (Fin.cast (by rfl) i)
private noncomputable def rowsPerm : Equiv.Perm (Fin 21) := Equiv.ofBijective rowIndex (by decide +kernel)
private noncomputable def colsPerm : Equiv.Perm (Fin 21) := Equiv.ofBijective colIndex (by decide +kernel)
private def reordered : Matrix (Fin 21) (Fin 21) ℤ :=
  fun i j => speziaMatrix 21 (colIndex j) (rowIndex i)
private theorem permanent_reordered : reordered.permanent = (speziaMatrix 21).permanent := by
  change (((speziaMatrix 21).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

private def prefixPairs : List ParityPair := [
  ([1,190,4845,38760,125970,184756,125970,38760,4845,190,1], [20,1140,15504,77520,167960,167960,77520,15504,1140,20]),
  ([1,152,2907,15504,25194,0,-25194,-15504,-2907,-152,-1], [18,798,7752,23256,16796,-16796,-23256,-7752,-798,-18]),
  ([1,118,1581,4488,-1326,-9724,-1326,4488,1581,118,1], [16,528,3264,3264,-7072,-7072,3264,3264,528,16]),
  ([1,88,731,272,-3094,0,3094,-272,-731,-88,-1], [14,322,952,-1496,-2652,2652,1496,-952,-322,-14]),
  ([1,62,237,-664,-494,1716,-494,-664,237,62,1], [12,172,-16,-1104,936,936,-1104,-16,172,12]),
  ([1,40,-5,-400,650,0,-650,400,5,-40,-1], [10,70,-248,-40,780,-780,40,248,-70,-10]),
  ([1,22,-83,8,338,-572,338,8,-83,22,1], [8,8,-160,352,-208,-208,352,-160,8,8])
]
private def suffixPairs : List ParityPair := [
  ([1,8,-69,176,-182,0,182,-176,69,-8,-1], [6,-22,-8,168,-364,364,-168,8,22,-6]),
  ([1,-2,-19,104,-238,308,-238,104,-19,-2,1], [4,-28,80,-112,56,56,-112,80,-28,4]),
  ([1,-8,27,-48,42,0,-42,48,-27,8,-1], [2,-18,72,-168,252,-252,168,-72,18,-2])
]
private def totalsOdd : List ℤ := [0,0,0,0,0,0,0,0,0,0]
private def totalsEven0 : List ℤ := [21,1330,20349,116280,293930,352716,203490,54264,5985,210,1]
private def totalsEven1 : List ℤ := [20,1340,20304,116400,293720,352968,203280,54384,5940,220,0]

private theorem matrixRows : (List.finRange 21).map (fun i => List.ofFn (reordered i)) =
    [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : ([1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 21 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem centerSub :
    listSubtract (totalsEven0 ++ totalsOdd) [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] = totalsEven1 ++ totalsOdd :=
  by decide +kernel
private def blockFlags : List (List Bool) := [[false,false,false,false,false,false,false],[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,false,true,true],[false,false,false,false,true,false,false],[false,false,false,false,true,false,true],[false,false,false,false,true,true,false],[false,false,false,false,true,true,true],[false,false,false,true,false,false,false],[false,false,false,true,false,false,true],[false,false,false,true,false,true,false],[false,false,false,true,false,true,true],[false,false,false,true,true,false,false],[false,false,false,true,true,false,true],[false,false,false,true,true,true,false],[false,false,false,true,true,true,true],[false,false,true,false,false,false,false],[false,false,true,false,false,false,true],[false,false,true,false,false,true,false],[false,false,true,false,false,true,true],[false,false,true,false,true,false,false],[false,false,true,false,true,false,true],[false,false,true,false,true,true,false],[false,false,true,false,true,true,true],[false,false,true,true,false,false,false],[false,false,true,true,false,false,true],[false,false,true,true,false,true,false],[false,false,true,true,false,true,true],[false,false,true,true,true,false,false],[false,false,true,true,true,false,true],[false,false,true,true,true,true,false],[false,false,true,true,true,true,true],[false,true,false,false,false,false,false],[false,true,false,false,false,false,true],[false,true,false,false,false,true,false],[false,true,false,false,false,true,true],[false,true,false,false,true,false,false],[false,true,false,false,true,false,true],[false,true,false,false,true,true,false],[false,true,false,false,true,true,true],[false,true,false,true,false,false,false],[false,true,false,true,false,false,true],[false,true,false,true,false,true,false],[false,true,false,true,false,true,true],[false,true,false,true,true,false,false],[false,true,false,true,true,false,true],[false,true,false,true,true,true,false],[false,true,false,true,true,true,true],[false,true,true,false,false,false,false],[false,true,true,false,false,false,true],[false,true,true,false,false,true,false],[false,true,true,false,false,true,true],[false,true,true,false,true,false,false],[false,true,true,false,true,false,true],[false,true,true,false,true,true,false],[false,true,true,false,true,true,true],[false,true,true,true,false,false,false],[false,true,true,true,false,false,true],[false,true,true,true,false,true,false],[false,true,true,true,false,true,true],[false,true,true,true,true,false,false],[false,true,true,true,true,false,true],[false,true,true,true,true,true,false],[false,true,true,true,true,true,true],[true,false,false,false,false,false,false],[true,false,false,false,false,false,true],[true,false,false,false,false,true,false],[true,false,false,false,false,true,true],[true,false,false,false,true,false,false],[true,false,false,false,true,false,true],[true,false,false,false,true,true,false],[true,false,false,false,true,true,true],[true,false,false,true,false,false,false],[true,false,false,true,false,false,true],[true,false,false,true,false,true,false],[true,false,false,true,false,true,true],[true,false,false,true,true,false,false],[true,false,false,true,true,false,true],[true,false,false,true,true,true,false],[true,false,false,true,true,true,true],[true,false,true,false,false,false,false],[true,false,true,false,false,false,true],[true,false,true,false,false,true,false],[true,false,true,false,false,true,true],[true,false,true,false,true,false,false],[true,false,true,false,true,false,true],[true,false,true,false,true,true,false],[true,false,true,false,true,true,true],[true,false,true,true,false,false,false],[true,false,true,true,false,false,true],[true,false,true,true,false,true,false],[true,false,true,true,false,true,true],[true,false,true,true,true,false,false],[true,false,true,true,true,false,true],[true,false,true,true,true,true,false],[true,false,true,true,true,true,true],[true,true,false,false,false,false,false],[true,true,false,false,false,false,true],[true,true,false,false,false,true,false],[true,true,false,false,false,true,true],[true,true,false,false,true,false,false],[true,true,false,false,true,false,true],[true,true,false,false,true,true,false],[true,true,false,false,true,true,true],[true,true,false,true,false,false,false],[true,true,false,true,false,false,true],[true,true,false,true,false,true,false],[true,true,false,true,false,true,true],[true,true,false,true,true,false,false],[true,true,false,true,true,false,true],[true,true,false,true,true,true,false],[true,true,false,true,true,true,true],[true,true,true,false,false,false,false],[true,true,true,false,false,false,true],[true,true,true,false,false,true,false],[true,true,true,false,false,true,true],[true,true,true,false,true,false,false],[true,true,true,false,true,false,true],[true,true,true,false,true,true,false],[true,true,true,false,true,true,true],[true,true,true,true,false,false,false],[true,true,true,true,false,false,true],[true,true,true,true,false,true,false],[true,true,true,true,false,true,true],[true,true,true,true,true,false,false],[true,true,true,true,true,false,true],[true,true,true,true,true,true,false],[true,true,true,true,true,true,true]]
private theorem blockFlags_ok : decisions prefixPairs.length = blockFlags := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block0_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false] = -10244686433842710747501290362939548186136771813073233293344768 :=
  by decide +kernel
private theorem block0_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true] = 915426966967037337674751154678810125260323102170424182554230784 :=
  by decide +kernel
private theorem block0_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false] = -15877717261362043528790813933516706163161614846885176689662361600 :=
  by decide +kernel
private theorem block0_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true] = 10808579868865935186961314150507601364266659962927335698126077952 :=
  by decide +kernel
private theorem block0_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false] = -65275664960925208403831173718277852361850374299601821424045522944 :=
  by decide +kernel
private theorem block0_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true] = -20579757621380016952725558790673165383013002888086090051508764672 :=
  by decide +kernel
private theorem block0_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false] = 87275723097361993374290039211193876029785495722386672239763259392 :=
  by decide +kernel
private theorem block0_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true] = 1891729460414827583362286253483198429964709114464545034312089600 :=
  by decide +kernel
private theorem block0_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false] = 4157216311117233732915861420196328057615287656457367387854419787776 :=
  by decide +kernel
private theorem block0_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true] = -3113325862962000299774487156979067428179697232306798387199718981632 :=
  by decide +kernel
private theorem block0_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false] = -5315282612991982704589826144796791630154248446804687214650494812160 :=
  by decide +kernel
private theorem block0_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true] = 4194506375839307761145961306644615213580422579339083450392288165888 :=
  by decide +kernel
private theorem block0_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false] = -2284022658141648256348381594484692561689021649674876166005634105344 :=
  by decide +kernel
private theorem block0_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true] = 1298069975549776086341660195639219287055396711409219117435831975936 :=
  by decide +kernel
private theorem block0_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false] = 3113890435269143773124530805644547490726582097319194173438217420800 :=
  by decide +kernel
private theorem block0_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true] = -2050770927982811727512737624864438587392317428912497960480145408000 :=
  by decide +kernel
private theorem block0_16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false] = -1122536363893813365823521977526589437732492111328768095497794265022464 :=
  by decide +kernel
private theorem block0_17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true] = 1103810781333515572529103034181800514644144781320090833461069167460352 :=
  by decide +kernel
private theorem block0_18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false] = 1091408452903435546167282406078733977248899395924635108791994565001216 :=
  by decide +kernel
private theorem block0_19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true] = -1072019160227539296345652226013481047669852994701439298046999933222912 :=
  by decide +kernel
private theorem block0_20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false] = 1383239418961877180391172587907921159543807213235674761250740438564864 :=
  by decide +kernel
private theorem block0_21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true] = -1364616019191544344768349133107681965257249506403088711560936594341888 :=
  by decide +kernel
private theorem block0_22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false] = -1350483748697362696092223412353839591592601895940766195203339406278656 :=
  by decide +kernel
private theorem block0_23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true] = 1331206517820853212853334743159459326201992675186144524550348757532672 :=
  by decide +kernel
private theorem block0_24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false] = 569064515587966508384011884963909980896546737304166738622283885051904 :=
  by decide +kernel
private theorem block0_25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true] = -552139726265627254464139298954185356733606893386124005821193341894656 :=
  by decide +kernel
private theorem block0_26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false] = -539893896956746851709988948890296170092203278265683048284164722786304 :=
  by decide +kernel
private theorem block0_27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true] = 522306858016472138496796280250258068117360540698492868038575223996416 :=
  by decide +kernel
private theorem block0_28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false] = -819584838086282974434975262230696421342719304780473988541265513283584 :=
  by decide +kernel
private theorem block0_29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true] = 802755635430860444266841791849232380293393645251558904276011563614208 :=
  by decide +kernel
private theorem block0_30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false] = 788434696542176765104735804896483064454831197977218027099857826611200 :=
  by decide +kernel
private theorem block0_31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true] = -770952595076401416200734492135972058084222328873891360728100173250560 :=
  by decide +kernel
private theorem block0_32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false] = 1330879759581669149702660260352563422810762635228253819159313965392068608 :=
  by decide +kernel
private theorem block0_33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true] = -1329557895535849547386435101173029031141058116841876542673828323499442176 :=
  by decide +kernel
private theorem block0_34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false] = -1321064481609062273726820381620516770971565446619416321431111309218283520 :=
  by decide +kernel
private theorem block0_35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true] = 1319746934517214220268563386993647976390231618071076710567097260583157760 :=
  by decide +kernel
private theorem block0_36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false] = -1290188003944819026840142829703043667662322965094583119113946062387150848 :=
  by decide +kernel
private theorem block0_37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true] = 1288875659845094697353972077974286490836804657416391935025049291125161984 :=
  by decide +kernel
private theorem block0_38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false] = 1280553088399555981309096335341936272037344547030601738625892987814543360 :=
  by decide +kernel
private theorem block0_39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true] = -1279245101060882716274712260640165475712139521148023406887886183274119168 :=
  by decide +kernel
private theorem block0_40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false] = -1369350092336514937710711720713773609429317577129083430758634080977289216 :=
  by decide +kernel
private theorem block0_41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true] = 1367942473456792434448647522795370166963322117854184882995499621616189440 :=
  by decide +kernel
private theorem block0_42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false] = 1359978521330752328110387637466842484413895081404139758155843675405418496 :=
  by decide +kernel
private theorem block0_43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true] = -1358575194410294886025109955810022494805748218438364653607978465520254976 :=
  by decide +kernel
private theorem block0_44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false] = 1327243873164478645322950029501802010865979217352980292074146674946080768 :=
  by decide +kernel
private theorem block0_45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true] = -1325848489685174752546572829996625561938902529291628749755602456127995904 :=
  by decide +kernel
private theorem block0_46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false] = -1318047961527851160776180715935979892235573962891553026124749097544974336 :=
  by decide +kernel
private theorem block0_47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true] = 1316656910606956594478317275933026667542604079119574206310014972984295424 :=
  by decide +kernel
private theorem block0_48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false] = -601607343797889255750868660916075138287384044511964140643533314766929920 :=
  by decide +kernel
private theorem block0_49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true] = 600631456851401381284306371306669267055947502526272124583027232835895296 :=
  by decide +kernel
private theorem block0_50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false] = 593368395372533878966567266445966616632047216475337857816425434192019456 :=
  by decide +kernel
private theorem block0_51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true] = -592395006257802980702063525789936657547990757499280203869900075155062784 :=
  by decide +kernel
private theorem block0_52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false] = 576428101329846736332028246328568591806765719874718977984024025671663616 :=
  by decide +kernel
private theorem block0_53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true] = -575463188802520423169536697496259234666474119438523733218421953806729216 :=
  by decide +kernel
private theorem block0_54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false] = -568355318206100370083731590039262727980024353459806433843881141656879104 :=
  by decide +kernel
private theorem block0_55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true] = 567392931062490463185052271935811558836819794642185813374714866063900672 :=
  by decide +kernel
private theorem block0_56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false] = 621116167397694688511958559018459032230381447863967553643009756102656000 :=
  by decide +kernel
private theorem block0_57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true] = -620055138012223674350834324793121843277569885825432831322347018622337024 :=
  by decide +kernel
private theorem block0_58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false] = -613097855171527800378906784956547629861319120473277658618367739892334592 :=
  by decide +kernel
private theorem block0_59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true] = 612039396328124167635156680504759452367799369518300924078579746716254208 :=
  by decide +kernel
private theorem block0_60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false] = -595026729555835799315160857224709783274517022141761193435635333736693760 :=
  by decide +kernel
private theorem block0_61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true] = 593979270489768123087515750009854628410080586397293051476169177618710528 :=
  by decide +kernel
private theorem block0_62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false] = 587170903501638683773265964467654225545982552921961123310036706316517376 :=
  by decide +kernel
private theorem block0_63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true] = -586126043263083574259224004226586429718659810073543146761222134777774080 :=
  by decide +kernel
private theorem block0_64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false] = -42637293705726186432997380685929449337093849629119826930947734756919345152 :=
  by decide +kernel
private theorem block0_65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true] = 42728614910664911149482338871788278166211334674830704190542340145866080256 :=
  by decide +kernel
private theorem block0_66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false] = 42778567221139064595874363031981654963971021067994587345263976510465769472 :=
  by decide +kernel
private theorem block0_67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true] = -42869865202525447156273803543117775447881130282935478442377755422726553600 :=
  by decide +kernel
private theorem block0_68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false] = 40130275054008850655066777957317976195077386254700953863239001031646904320 :=
  by decide +kernel
private theorem block0_69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true] = -40222089015955034287397178998453539984275897306410828878766654215417757696 :=
  by decide +kernel
private theorem block0_70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false] = -40272062410290880004914913635927151805851598742838587237404147848079998976 :=
  by decide +kernel
private theorem block0_71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true] = 40363852659754077121196904059028713516574303161471622765266296712651079680 :=
  by decide +kernel
private theorem block0_72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false] = 42200964879107772455162975840713655156081987714704601609591900294657081344 :=
  by decide +kernel
private theorem block0_73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true] = -42288078300459369257185525005230844432170936112154229344248758873245089792 :=
  by decide +kernel
private theorem block0_74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false] = -42359062261471310451480129439995959478869466477916931300878914841894453248 :=
  by decide +kernel
private theorem block0_75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true] = 42446152219407176112121004685647484926809202414165413411564971275178737664 :=
  by decide +kernel
private theorem block0_76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false] = -39701683838297200226340839773803519354732288054186230508041883120505454592 :=
  by decide +kernel
private theorem block0_77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true] = 39789286157279795397129103629093946354240685638707248045980232624245833728 :=
  by decide +kernel
private theorem block0_78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false] = 39860308496546030593543560103135630419387078742800695064281624620663046144 :=
  by decide +kernel
private theorem block0_79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true] = -39947886864482074169652148571903302586982830801956936359921005002959618048 :=
  by decide +kernel
private theorem block0_80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false] = 10992369484324967008555834592173512819346136866623815958763969585071783936 :=
  by decide +kernel
private theorem block0_81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true] = -11097482447930207089679713366804487343357876436839746119333858904691965952 :=
  by decide +kernel
private theorem block0_82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false] = -11086651781144889408470500465794074123841965259904685917301479182912454656 :=
  by decide +kernel
private theorem block0_83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true] = 11191732875526805823644977746885705243735968474333136562082455075355099136 :=
  by decide +kernel
private theorem block0_84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false] = -8759282766915518112433426000105386325745028862808118489053894204391948288 :=
  by decide +kernel
private theorem block0_85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true] = 8864921568303493290793398435764799414743708138779969017957482132655833088 :=
  by decide +kernel
private theorem block0_86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false] = 8853885821341024346006613080854240921846949328528493644237851718095732736 :=
  by decide +kernel
private theorem block0_87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true] = -8959492269545222762489788044042678302513365464721987387568424397924466688 :=
  by decide +kernel
private theorem block0_88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false] = -10083798697168443744790926101276422623088218954124608971481221838126710784 :=
  by decide +kernel
private theorem block0_89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true] = 10184408415181365075765660119055047557695341008237473035993558792773042176 :=
  by decide +kernel
private theorem block0_90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false] = 10196029289870818754727145034979027039927032743922222794480608809985245184 :=
  by decide +kernel
private theorem block0_91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true] = -10296606933743182859379898776797433458805238904129579935181666972929622016 :=
  by decide +kernel
private theorem block0_92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false] = 7856965111129588414799908508557084175050118904018309918767499016270774272 :=
  by decide +kernel
private theorem block0_93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true] = -7958096870970373576861219767148852344770386059498448223339648102965444608 :=
  by decide +kernel
private theorem block0_94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false] = -7969529408319147325794085878166589813514500839414614248859149118166007808 :=
  by decide +kernel
private theorem block0_95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true] = 8070628611344864412061355731314426243493982006792211811818971421443358720 :=
  by decide +kernel
private theorem block0_96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false] = 20006856865412153085944536820810851384487589987293099465347438943601164288 :=
  by decide +kernel
private theorem block0_97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true] = -20089203563763425536547581945202919674461390182768454652950633189663047680 :=
  by decide +kernel
private theorem block0_98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false] = -20178164810751940168038162959320427007194080112827000850977960040104722432 :=
  by decide +kernel
private theorem block0_99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true] = 20260490629338123068146258454521860225490978469588632214069052444669640704 :=
  by decide +kernel
private theorem block0_100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false] = -18148604141129532867029532666899679236745976446851533579342657556834156544 :=
  by decide +kernel
private theorem block0_101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true] = 18231167002850137171835705994711420264220573551735861061837514437375819776 :=
  by decide +kernel
private theorem block0_102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false] = 18320865420618916572147727621450947900331626826783430202756270552357273600 :=
  by decide +kernel
private theorem block0_103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true] = -18403406966411470488193616000906893962289682444983520203409511516488073216 :=
  by decide +kernel
private theorem block0_104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false] = -19671580499775554556755478725310420712943475576613406884374489037491142656 :=
  by decide +kernel
private theorem block0_105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true] = 19751093926099964673656913722949236214753746843095247116700584100864458752 :=
  by decide +kernel
private theorem block0_106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false] = 19853907189030627292098912067677806105661306907690642934392682514359517184 :=
  by decide +kernel
private theorem block0_107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true] = -19933399484314506296390348788878983528382821473809437665052549403572699136 :=
  by decide +kernel
private theorem block0_108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false] = 17818041827214945086949531213327974223345769981178359706849538062690549760 :=
  by decide +kernel
private theorem block0_109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true] = -17897766390727371031925235288207140424694121445949583004220803349682847744 :=
  by decide +kernel
private theorem block0_110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false] = -18001342190883811012404034762487181465263690980169852524854741091701751808 :=
  by decide +kernel
private theorem block0_111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true] = 18081045188617018602153219002283463546791913204819707885289185582455455744 :=
  by decide +kernel
private theorem block0_112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false] = 8323305687128703672360119015093441199894203619950877096043680368806592512 :=
  by decide +kernel
private theorem block0_113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true] = -8230699754663286469459262404450245587365805029934596182028605649422647296 :=
  by decide +kernel
private theorem block0_114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false] = -8180283834374233890895233325923949837531394350949081267379589645376421888 :=
  by decide +kernel
private theorem block0_115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true] = 8087707036711696107808760167426347364591113807689423297442682442568695808 :=
  by decide +kernel
private theorem block0_116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false] = -10023640399104597029039216599528824166266461944085505922275298520661491712 :=
  by decide +kernel
private theorem block0_117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true] = 9930786471034873640596317610769417558254576238586585661899864543363858432 :=
  by decide +kernel
private theorem block0_118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false] = 9879873859840188969847383363352997574991347083116219400028043035826716672 :=
  by decide +kernel
private theorem block0_119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true] = -9787049500203936685954135363260595024738866725902554668967800033104625664 :=
  by decide +kernel
private theorem block0_120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false] = -9027726460216637418728590540294510329581929749478932443347702432646823936 :=
  by decide +kernel
private theorem block0_121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true] = 8938249499668364602912997157565860702399814351355746249135508561470685184 :=
  by decide +kernel
private theorem block0_122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false] = 8872648077635618848936909614568880167915983071701708570990007423518900224 :=
  by decide +kernel
private theorem block0_123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true] = -8783200468902183072559682612830496843782397645024836802391303843351625728 :=
  by decide +kernel
private theorem block0_124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false] = 10725094162873349443945088273180886310419855388083385029332600745508208640 :=
  by decide +kernel
private theorem block0_125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true] = -10635374168551429227142123975777171961087216047847222085983507378979471360 :=
  by decide +kernel
private theorem block0_126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false] = -10569251251049622038601864061303816355039734219678029239003520705547468800 :=
  by decide +kernel
private theorem block0_127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true] = 10479561040757391169328764715210633002874834679636889396220887656076148736 :=
  by decide +kernel
private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 10543952964322446010671989165609363245573902642835316960919552 := by
  rw [evaluateReflected_blocks, blockFlags_ok]
  simp only [blockFlags, List.map_cons, List.map_nil,
    block0_0, block0_1, block0_2, block0_3, block0_4, block0_5,
    block0_6, block0_7, block0_8, block0_9, block0_10, block0_11,
    block0_12, block0_13, block0_14, block0_15, block0_16, block0_17,
    block0_18, block0_19, block0_20, block0_21, block0_22, block0_23,
    block0_24, block0_25, block0_26, block0_27, block0_28, block0_29,
    block0_30, block0_31, block0_32, block0_33, block0_34, block0_35,
    block0_36, block0_37, block0_38, block0_39, block0_40, block0_41,
    block0_42, block0_43, block0_44, block0_45, block0_46, block0_47,
    block0_48, block0_49, block0_50, block0_51, block0_52, block0_53,
    block0_54, block0_55, block0_56, block0_57, block0_58, block0_59,
    block0_60, block0_61, block0_62, block0_63, block0_64, block0_65,
    block0_66, block0_67, block0_68, block0_69, block0_70, block0_71,
    block0_72, block0_73, block0_74, block0_75, block0_76, block0_77,
    block0_78, block0_79, block0_80, block0_81, block0_82, block0_83,
    block0_84, block0_85, block0_86, block0_87, block0_88, block0_89,
    block0_90, block0_91, block0_92, block0_93, block0_94, block0_95,
    block0_96, block0_97, block0_98, block0_99, block0_100, block0_101,
    block0_102, block0_103, block0_104, block0_105, block0_106, block0_107,
    block0_108, block0_109, block0_110, block0_111, block0_112, block0_113,
    block0_114, block0_115, block0_116, block0_117, block0_118, block0_119,
    block0_120, block0_121, block0_122, block0_123, block0_124, block0_125,
    block0_126, block0_127]
  decide +kernel
private theorem rowLengths1 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven1.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block1_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,false] = -7029718633426564533339591650139815762372082601563360013058048 :=
  by decide +kernel
private theorem block1_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false,true] = 610461728063221863855842229638402426636321076690236856653053952 :=
  by decide +kernel
private theorem block1_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,false] = -10963224142247124021120514759527692915039718952407809770597122048 :=
  by decide +kernel
private theorem block1_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true,true] = 6061910270336387732478071539200108607631421469906271919264497664 :=
  by decide +kernel
private theorem block1_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,false] = -65206444391085917335174941058359420789624652317176514704471752704 :=
  by decide +kernel
private theorem block1_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false,true] = 7884727662293938065880958846667844690541587507528383431555678208 :=
  by decide +kernel
private theorem block1_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,false] = 66911806560018026123477202497132696068010515639633254884711596032 :=
  by decide +kernel
private theorem block1_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true,true] = -6600746491458350682660444728236806930918913790500411152908943360 :=
  by decide +kernel
private theorem block1_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,false] = 2962647334582834225993131232476048839571189425793613613657399230464 :=
  by decide +kernel
private theorem block1_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false,true] = -1923846885622091074821544191178977791353102332032851461454744780800 :=
  by decide +kernel
private theorem block1_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,false] = -4112927805443339239323338404113080355777354245153901889562578255872 :=
  by decide +kernel
private theorem block1_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true,true] = 2994421403382900934765159674447442157981392881516313058236252028928 :=
  by decide +kernel
private theorem block1_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,false] = -1566386871813007014003760093783651649509194987790466574257045372928 :=
  by decide +kernel
private theorem block1_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false,true] = 551457956239199699716901085116799056022719599401255072145304715264 :=
  by decide +kernel
private theorem block1_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,false] = 2397075078098845350673435177399637610504772323651425444465215537152 :=
  by decide +kernel
private theorem block1_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true,true] = -1301708294565248128336186617485906712520712820791080936990794842112 :=
  by decide +kernel
private theorem block1_16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,false] = -1167586129444194368482494249308805119616176260410359579732154578370560 :=
  by decide +kernel
private theorem block1_17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false,true] = 1149095074068930854186043845188789021728693482829717607375175663222784 :=
  by decide +kernel
private theorem block1_18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,false] = 1133650476117242469313035189843416581099413887624376633885425515102208 :=
  by decide +kernel
private theorem block1_19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true,true] = -1114491076466989777110786765307553352075154506275840798925146378207232 :=
  by decide +kernel
private theorem block1_20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,false] = 1442289791712071854876615052047129424448301287824118490772753098997760 :=
  by decide +kernel
private theorem block1_21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false,true] = -1423837112382431604506062614674159295454269308878836903707190533029888 :=
  by decide +kernel
private theorem block1_22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,false] = -1406656610941688281999482276849649604786610046153512078925946494648320 :=
  by decide +kernel
private theorem block1_23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true,true] = 1387545759601358849314737712151586740090495119309811503927525266948096 :=
  by decide +kernel
private theorem block1_24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,false] = 589369964857897923983264639673857158203658761339282305398318831763456 :=
  by decide +kernel
private theorem block1_25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false,true] = -572698668000376064386069290125493784059897757904308637579432825978880 :=
  by decide +kernel
private theorem block1_26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,false] = -557488311262327715307850770491543496182590676528502105493078057943040 :=
  by decide +kernel
private theorem block1_27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true,true] = 540152950396677893370348392258315245954171787951425408065356773195776 :=
  by decide +kernel
private theorem block1_28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,false] = -852610628740068881879196994804243377504428626010801293479612096970752 :=
  by decide +kernel
private theorem block1_29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false,true] = 835974874436121265562974982386162862049861503790922768996200175632384 :=
  by decide +kernel
private theorem block1_30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,false] = 818686868845499210536384834336505746678915137954301976325019391754240 :=
  by decide +kernel
private theorem block1_31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true,true] = -801396689114549513784633099450902522436316166526072056650050509471744 :=
  by decide +kernel
private theorem block1_32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,false] = 1364783183129066717483524664179957222743286542112631464329502356475478016 :=
  by decide +kernel
private theorem block1_33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false,true] = -1363484523596498752902529547913192522580655960944275751250393021483581440 :=
  by decide +kernel
private theorem block1_34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,false] = -1354840986693399016978469646748025249737908331323394998566928887140319232 :=
  by decide +kernel
private theorem block1_35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true,true] = 1353546523732313877376676087721693866886840754529459217979506143898107904 :=
  by decide +kernel
private theorem block1_36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,false] = -1323921427698020034484984975835167224335206202902514919801852249080070144 :=
  by decide +kernel
private theorem block1_37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false,true] = 1322631966202434379727322067319493430837331496877390083991642161656365056 :=
  by decide +kernel
private theorem block1_38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,false] = 1314161187472558311473776047248535417451800820714743425618690132649443328 :=
  by decide +kernel
private theorem block1_39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true,true] = -1312875963083417439160303877122572741924995940835214729895626341078794240 :=
  by decide +kernel
private theorem block1_40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,false] = -1406314004139628012684831374220699023687498567024621945068610842479558656 :=
  by decide +kernel
private theorem block1_41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false,true] = 1404930122193317905784604578482756930524463585473909303072785775703621632 :=
  by decide +kernel
private theorem block1_42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,false] = 1396814980736979842285817813958567347163257017167685275684889945343787008 :=
  by decide +kernel
private theorem block1_43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true,true] = -1395435265764115235501917588470572179305689858187745867243804010987126784 :=
  by decide +kernel
private theorem block1_44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,false] = 1364009493085730238071721900174395597912119501771160781177909835531812864 :=
  by decide +kernel
private theorem block1_45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false,true] = -1362637496950922037896661520577148926048248275819044898906511565471612928 :=
  by decide +kernel
private theorem block1_46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,false] = -1354687739292353982299304137246378303296847369592115409039031829954297856 :=
  by decide +kernel
private theorem block1_47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true,true] = 1353319951460899410328756606669742017215225064261801900877444855814422528 :=
  by decide +kernel
private theorem block1_48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,false] = -615185659391577025590244991915017551657356624293061721960396012457558016 :=
  by decide +kernel
private theorem block1_49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false,true] = 614213104663081747396254695211137645702005862041493141719156521783263232 :=
  by decide +kernel
private theorem block1_50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,false] = 606835135206633641262395365363842438895645740653646044841298004526759936 :=
  by decide +kernel
private theorem block1_51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true,true] = -605864976063720554923453142472195237144798973351018007441296395224481792 :=
  by decide +kernel
private theorem block1_52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,false] = 590001313781265109412894820497605746892162981549077146375570987566497792 :=
  by decide +kernel
private theorem block1_53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false,true] = -589039653486203241321952222360590149923289766939288484122954060703727616 :=
  by decide +kernel
private theorem block1_54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,false] = -581818412236604889240985547725497074417205307942740167418509749622145024 :=
  by decide +kernel
private theorem block1_55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true,true] = 580859175976943290278490583015471486563231923611247848161264263374045184 :=
  by decide +kernel
private theorem block1_56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,false] = 636831184745303913361160573675070548743250626546574838173569419646599168 :=
  by decide +kernel
private theorem block1_57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false,true] = -635773851528025845959089966891494361615874335736266357284766533468291072 :=
  by decide +kernel
private theorem block1_58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,false] = -628701068765958306886451899312933484967011646523729980130364747811913728 :=
  by decide +kernel
private theorem block1_59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true,true] = 627646199456716154107836316038509052174518072084956679576459584412319744 :=
  by decide +kernel
private theorem block1_60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,false] = -610713869670227259892089912603109849828326132879236534897516286465540096 :=
  by decide +kernel
private theorem block1_61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,true] = 609670001191951536190513063639285965043804536023995923331321495195484160 :=
  by decide +kernel
private theorem block1_62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,false] = 602747713055218168937348997956757294053869821024487749602828399925002240 :=
  by decide +kernel
private theorem block1_63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,true] = -601706337670915510418781522227413948598319627269520408547694095881994240 :=
  by decide +kernel
private theorem block1_64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,false] = -45557399592315056588164706270668794981079988986143842419336989728128892928 :=
  by decide +kernel
private theorem block1_65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false,true] = 45654575321207140927587393492655629842910699916942855691931472833365934080 :=
  by decide +kernel
private theorem block1_66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,false] = 45693104589063228092891176166833445399845689425984756822717719850820567040 :=
  by decide +kernel
private theorem block1_67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true,true] = -45790255326226995061558435659628138710874611540481572635595286258548473856 :=
  by decide +kernel
private theorem block1_68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,false] = 43037416497567624967292875235148610903473596669327947820157513404503818240 :=
  by decide +kernel
private theorem block1_69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false,true] = -43135088144383274145111677516161096889276586738319048887315361024603848704 :=
  by decide +kernel
private theorem block1_70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,false] = -43173630092783435907257742950017906613255416206189313228084058424896126976 :=
  by decide +kernel
private theorem block1_71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true,true] = 43271276260442417111529824951260460643714867280982236606168648318023892992 :=
  by decide +kernel
private theorem block1_72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,false] = 45149505231334912663369573060349956198407868330219774248519941885890920448 :=
  by decide +kernel
private theorem block1_73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false,true] = -45242442575366177881583997872587094030708687549688455481055497144345034752 :=
  by decide +kernel
private theorem block1_74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,false] = -45302010466345646838289719718090019373820570350039255627406578513755504640 :=
  by decide +kernel
private theorem block1_75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true,true] = 45394922593126381513562019342855371847964111279386318460392306905538625536 :=
  by decide +kernel
private theorem block1_76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,false] = -42637574112669130060100166032423834399186668621417414346101120902000279552 :=
  by decide +kernel
private theorem block1_77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false,true] = 42731003459852630413523790925469899235398946901262258419510934939631616000 :=
  by decide +kernel
private theorem block1_78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,false] = 42790601337420668832867188603091842173460201816394581079215124859704049664 :=
  by decide +kernel
private theorem block1_79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true,true] = -42884004981234153249043800061897708666547913994253486143453038646571040768 :=
  by decide +kernel
private theorem block1_80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,false] = 13028106924796354970220508197158717412849216607120993724635248926744641536 :=
  by decide +kernel
private theorem block1_81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false,true] = -13139153740768219604675579042565039255178926928612436132205930595680780288 :=
  by decide +kernel
private theorem block1_82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,false] = -13117266692818460639655009000797598305020189342893530173330437188031086592 :=
  by decide +kernel
private theorem block1_83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true,true] = 13228280017984543968788496647014536416127020235937129823552214104688033792 :=
  by decide +kernel
private theorem block1_84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,false] = -10780319603527728586541294896572899951545446960887187264476485584873848832 :=
  by decide +kernel
private theorem block1_85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,true] = 10891895062798426131784865152417624809781568201562334817275317920892715008 :=
  by decide +kernel
private theorem block1_86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,false] = 10869794641845247062150439873388636302929055871345472787433469182962827264 :=
  by decide +kernel
private theorem block1_87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,true] = -10981336127816061189137599538091951478749062595095604349597492348496904192 :=
  by decide +kernel
private theorem block1_88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,false] = -12143829781283912529586945067316136020464572795261493349745153145378439168 :=
  by decide +kernel
private theorem block1_89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false,true] = 12250340778252035308645413972285171799375113890388867133607692544325451776 :=
  by decide +kernel
private theorem block1_90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,false] = 12250915910258138288497459461685516933938695340758512672241091309471793152 :=
  by decide +kernel
private theorem block1_91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true,true] = -12357393226296540849805061231344188000431626269545648991901152194435481600 :=
  by decide +kernel
private theorem block1_92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,false] = 9902619719242982861064513292834844656252616133570375659952460125098213376 :=
  by decide +kernel
private theorem block1_93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false,true] = -10009655508305849742148782462001883927144486558496607970593286775266869248 :=
  by decide +kernel
private theorem block1_94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,false] = -10010034019754977079921631568843137996303832355460851992376724274412519424 :=
  by decide +kernel
private theorem block1_95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true,true] = 10117035646689105582791067124819594223377469328106080584741581102453358592 :=
  by decide +kernel
private theorem block1_96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,false] = 22610607538119173115554177932166632648214180692394166172313175062000697344 :=
  by decide +kernel
private theorem block1_97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false,true] = -22697454002800004347119326379854681870601313630924656095594307973973803008 :=
  by decide +kernel
private theorem block1_98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,false] = -22776934935645504493371156109090174197793450538189510119215157717072084992 :=
  by decide +kernel
private theorem block1_99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true,true] = 22863757900608778908450154915559045398431268529505564824892210528978468864 :=
  by decide +kernel
private theorem block1_100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,false] = -20742739095152390728362037627115543437323362776135841036408577526383771648 :=
  by decide +kernel
private theorem block1_101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false,true] = 20829805845792638596630761302376703769953061901848576957640366658387181568 :=
  by decide +kernel
private theorem block1_102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,false] = 20910018831767696185043294021511379375006282359985978064401417647918415872 :=
  by decide +kernel
private theorem block1_103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true,true] = -20997061647944255211405215249736366983340941357513279630455005777431101440 :=
  by decide +kernel
private theorem block1_104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,false] = -22307445145136935385460266578655158944740305339267831224608929345639022592 :=
  by decide +kernel
private theorem block1_105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false,true] = 22391437324033868836322996839399730496980205135702326913815275448511234048 :=
  by decide +kernel
private theorem block1_106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,false] = 22484767442650049177208784087956966946943984041905291365151615794232164352 :=
  by decide +kernel
private theorem block1_107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true,true] = -22568735884721890467953906076809039771033493702538570079599113431452483584 :=
  by decide +kernel
private theorem block1_108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,false] = 20444498418576306744288365555484548256156010023999766807587563159313973248 :=
  by decide +kernel
private theorem block1_109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false,true] = -20528705805038513295985311832971182810997907073765347381623618187951079424 :=
  by decide +kernel
private theorem block1_110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,false] = -20622793350333587361670548055987042271035064474243465655093524158201462784 :=
  by decide +kernel
private theorem block1_111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true,true] = 20706976566656517566879908906278323603145362613619643597569633369829933056 :=
  by decide +kernel
private theorem block1_112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,false] = 6476644427838973190230440108586315457843728894165677261584796775490781184 :=
  by decide +kernel
private theorem block1_113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false,true] = -6379392847591664884033234257578585875371842710989648747416222137229246464 :=
  by decide +kernel
private theorem block1_114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,false] = -6338080219329611155768285274172395279820193399504456558939613636522409984 :=
  by decide +kernel
private theorem block1_115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true,true] = 6240860263743605584654715232160438232224053967586537491369299137248886784 :=
  by decide +kernel
private theorem block1_116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,false] = -8188391353643764726844576312066855437609604032256730835730354177272971264 :=
  by decide +kernel
private theorem block1_117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false,true] = 8090888015139096408245386186611905013868410579474264232352193380188422144 :=
  by decide +kernel
private theorem block1_118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,false] = 8049083726817701957670046128168150727931442325057284739379569439614697472 :=
  by decide +kernel
private theorem block1_119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true,true] = -7951612445220777895537123313686330494423275892761846850880751642326597632 :=
  by decide +kernel
private theorem block1_120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,false] = -7151676271118466593592488515843714457182160051759418422857137509357322240 :=
  by decide +kernel
private theorem block1_121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false,true] = 7057576489238859035245468189254791391391264817353930616748244115625345024 :=
  by decide +kernel
private theorem block1_122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,false] = 7001077759839434428393951379000682966668729980034084071100302947250077696 :=
  by decide +kernel
private theorem block1_123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true,true] = -6907009805057371447907055517285178780265272364123098404974209050934771712 :=
  by decide +kernel
private theorem block1_124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,false] = 8860239794752528342555432567745969890829368461384536690752183736123523072 :=
  by decide +kernel
private theorem block1_125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false,true] = -8765893268598431497318248590605243542940034577291569824434984769982300160 :=
  by decide +kernel
private theorem block1_126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,false] = -8708878069534821111694874025853858770334051114231942904937322793712746496 :=
  by decide +kernel
private theorem block1_127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true,true] = 8614563801301191290946877006357009333218472305122762227075709281668956160 :=
  by decide +kernel
private theorem subtotal1 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven1 totalsOdd = 10534117113802233668056229349568783832365131998882872267112448 := by
  rw [evaluateReflected_blocks, blockFlags_ok]
  simp only [blockFlags, List.map_cons, List.map_nil,
    block1_0, block1_1, block1_2, block1_3, block1_4, block1_5,
    block1_6, block1_7, block1_8, block1_9, block1_10, block1_11,
    block1_12, block1_13, block1_14, block1_15, block1_16, block1_17,
    block1_18, block1_19, block1_20, block1_21, block1_22, block1_23,
    block1_24, block1_25, block1_26, block1_27, block1_28, block1_29,
    block1_30, block1_31, block1_32, block1_33, block1_34, block1_35,
    block1_36, block1_37, block1_38, block1_39, block1_40, block1_41,
    block1_42, block1_43, block1_44, block1_45, block1_46, block1_47,
    block1_48, block1_49, block1_50, block1_51, block1_52, block1_53,
    block1_54, block1_55, block1_56, block1_57, block1_58, block1_59,
    block1_60, block1_61, block1_62, block1_63, block1_64, block1_65,
    block1_66, block1_67, block1_68, block1_69, block1_70, block1_71,
    block1_72, block1_73, block1_74, block1_75, block1_76, block1_77,
    block1_78, block1_79, block1_80, block1_81, block1_82, block1_83,
    block1_84, block1_85, block1_86, block1_87, block1_88, block1_89,
    block1_90, block1_91, block1_92, block1_93, block1_94, block1_95,
    block1_96, block1_97, block1_98, block1_99, block1_100, block1_101,
    block1_102, block1_103, block1_104, block1_105, block1_106, block1_107,
    block1_108, block1_109, block1_110, block1_111, block1_112, block1_113,
    block1_114, block1_115, block1_116, block1_117, block1_118, block1_119,
    block1_120, block1_121, block1_122, block1_123, block1_124, block1_125,
    block1_126, block1_127]
  decide +kernel
theorem spezia_permanent21 : (speziaMatrix 21).permanent = 9835850520212342615759816040579413208770643952444693807104 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  change ryserTree (totalsEven0 ++ totalsOdd) (reflectedRows (prefixPairs ++ suffixPairs)) -
    ryserTree (listSubtract (totalsEven0 ++ totalsOdd) [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0])
      (reflectedRows (prefixPairs ++ suffixPairs)) = _
  rw [centerSub, ← evaluateReflected_correct _ _ _ rowLengths0,
    ← evaluateReflected_correct _ _ _ rowLengths1, subtotal0, subtotal1]
  decide +kernel
