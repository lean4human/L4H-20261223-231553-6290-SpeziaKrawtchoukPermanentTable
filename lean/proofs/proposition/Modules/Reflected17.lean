import Target
import SplitFactored

private def rowIndex (i : Fin 17) : Fin 17 :=
  ([8,0,16,1,15,2,14,3,13,4,12,5,11,6,10,7,9] : List (Fin 17)).get (Fin.cast (by rfl) i)
private def colIndex (i : Fin 17) : Fin 17 :=
  ([0,2,4,6,8,10,12,14,16,1,3,5,7,9,11,13,15] : List (Fin 17)).get (Fin.cast (by rfl) i)
private noncomputable def rowsPerm : Equiv.Perm (Fin 17) := Equiv.ofBijective rowIndex (by decide +kernel)
private noncomputable def colsPerm : Equiv.Perm (Fin 17) := Equiv.ofBijective colIndex (by decide +kernel)
private def reordered : Matrix (Fin 17) (Fin 17) ℤ :=
  fun i j => speziaMatrix 17 (colIndex j) (rowIndex i)
private theorem permanent_reordered : reordered.permanent = (speziaMatrix 17).permanent := by
  change (((speziaMatrix 17).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

private def prefixPairs : List ParityPair := [
  ([1,120,1820,8008,12870,8008,1820,120,1], [16,560,4368,11440,11440,4368,560,16]),
  ([1,90,910,2002,0,-2002,-910,-90,-1], [14,350,1638,1430,-1430,-1638,-350,-14]),
  ([1,64,364,0,-858,0,364,64,1], [12,196,364,-572,-572,364,196,12]),
  ([1,42,78,-286,0,286,-78,-42,-1], [10,90,-78,-286,286,78,-90,-10]),
  ([1,24,-36,-88,198,-88,-36,24,1], [8,24,-120,88,88,-120,24,8]),
  ([1,10,-50,66,0,-66,50,-10,-1], [6,-10,-34,110,-110,34,10,-6])
]
private def suffixPairs : List ParityPair := [
  ([1,0,-20,64,-90,64,-20,0,1], [4,-20,36,-20,-20,36,-20,4]),
  ([1,-6,14,-14,0,14,-14,6,-1], [2,-14,42,-70,70,-42,14,-2])
]
private def totalsOdd : List ℤ := [0,0,0,0,0,0,0,0]
private def totalsEven0 : List ℤ := [17,680,6188,19448,24310,12376,2380,136,1]
private def totalsEven1 : List ℤ := [16,688,6160,19504,24240,12432,2352,144,0]

private theorem matrixRows : (List.finRange 17).map (fun i => List.ofFn (reordered i)) =
    [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : ([1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 17 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem centerSub :
    listSubtract (totalsEven0 ++ totalsOdd) [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] = totalsEven1 ++ totalsOdd :=
  by decide +kernel
private def blockFlags : List (List Bool) := [[false,false,false,false,false,false],[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,false,true,true],[false,false,false,true,false,false],[false,false,false,true,false,true],[false,false,false,true,true,false],[false,false,false,true,true,true],[false,false,true,false,false,false],[false,false,true,false,false,true],[false,false,true,false,true,false],[false,false,true,false,true,true],[false,false,true,true,false,false],[false,false,true,true,false,true],[false,false,true,true,true,false],[false,false,true,true,true,true],[false,true,false,false,false,false],[false,true,false,false,false,true],[false,true,false,false,true,false],[false,true,false,false,true,true],[false,true,false,true,false,false],[false,true,false,true,false,true],[false,true,false,true,true,false],[false,true,false,true,true,true],[false,true,true,false,false,false],[false,true,true,false,false,true],[false,true,true,false,true,false],[false,true,true,false,true,true],[false,true,true,true,false,false],[false,true,true,true,false,true],[false,true,true,true,true,false],[false,true,true,true,true,true],[true,false,false,false,false,false],[true,false,false,false,false,true],[true,false,false,false,true,false],[true,false,false,false,true,true],[true,false,false,true,false,false],[true,false,false,true,false,true],[true,false,false,true,true,false],[true,false,false,true,true,true],[true,false,true,false,false,false],[true,false,true,false,false,true],[true,false,true,false,true,false],[true,false,true,false,true,true],[true,false,true,true,false,false],[true,false,true,true,false,true],[true,false,true,true,true,false],[true,false,true,true,true,true],[true,true,false,false,false,false],[true,true,false,false,false,true],[true,true,false,false,true,false],[true,true,false,false,true,true],[true,true,false,true,false,false],[true,true,false,true,false,true],[true,true,false,true,true,false],[true,true,false,true,true,true],[true,true,true,false,false,false],[true,true,true,false,false,true],[true,true,true,false,true,false],[true,true,true,false,true,true],[true,true,true,true,false,false],[true,true,true,true,false,true],[true,true,true,true,true,false],[true,true,true,true,true,true]]
private theorem blockFlags_ok : decisions prefixPairs.length = blockFlags := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block0_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false] = -164264468695598699036040029235314688000 :=
  by decide +kernel
private theorem block0_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true] = -258931560071247141999217961251897344000 :=
  by decide +kernel
private theorem block0_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false] = -17378497413058492349984380668914486476800 :=
  by decide +kernel
private theorem block0_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true] = -73709418696366949070935476955821373390848 :=
  by decide +kernel
private theorem block0_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false] = 24556511302738278197847783381061903319040 :=
  by decide +kernel
private theorem block0_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true] = -388654392716636379344199944920318894669824 :=
  by decide +kernel
private theorem block0_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false] = 1357044198077475428581274060996040191901696 :=
  by decide +kernel
private theorem block0_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true] = -940648001621889216950079694449651379863552 :=
  by decide +kernel
private theorem block0_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false] = -30319475711179127081696271446731771642642432 :=
  by decide +kernel
private theorem block0_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true] = 30230866477474449723901846974982111761530880 :=
  by decide +kernel
private theorem block0_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false] = 35501321567526427051167862602911126420193280 :=
  by decide +kernel
private theorem block0_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true] = -34646589630059647387215978197914770493931520 :=
  by decide +kernel
private theorem block0_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false] = 1642311539456201841960851321747922302795776 :=
  by decide +kernel
private theorem block0_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true] = -3225207799121222022002403248050995229360128 :=
  by decide +kernel
private theorem block0_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false] = -9099030585133757717474778235591447952752640 :=
  by decide +kernel
private theorem block0_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true] = 9933745074999262737609426494821256323399680 :=
  by decide +kernel
private theorem block0_16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false] = 14073024857284174369871194929594230526443520000 :=
  by decide +kernel
private theorem block0_17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true] = -14237661304098590004378759348688032337441587200 :=
  by decide +kernel
private theorem block0_18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false] = -14046095978384429862912268831784806993090314240 :=
  by decide +kernel
private theorem block0_19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true] = 14205576695184971670712254116460234486839246848 :=
  by decide +kernel
private theorem block0_20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false] = -12947693014103890405829742386516643641649266688 :=
  by decide +kernel
private theorem block0_21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true] = 13133182220074951151070315475171013226326392832 :=
  by decide +kernel
private theorem block0_22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false] = 12902550569441203928080295670901966629110808576 :=
  by decide +kernel
private theorem block0_23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true] = -13082720770618605251530234924232552195714711552 :=
  by decide +kernel
private theorem block0_24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false] = -8490988605622263225402733791023736045717946368 :=
  by decide +kernel
private theorem block0_25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true] = 8627599796663000613716330331083676405014200320 :=
  by decide +kernel
private theorem block0_26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false] = 8525772974239861527277694091350717620027392000 :=
  by decide +kernel
private theorem block0_27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true] = -8658238814361316978049719787673194149749719040 :=
  by decide +kernel
private theorem block0_28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false] = 7337966652980776768468980057587227837555802112 :=
  by decide +kernel
private theorem block0_29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true] = -7490518383921017712725878071961410500875517952 :=
  by decide +kernel
private theorem block0_30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false] = -7355969058931092377094443707046666701394411520 :=
  by decide +kernel
private theorem block0_31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true] = 7504237728757866511780514292181102190741422080 :=
  by decide +kernel
private theorem block0_32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false] = -257945881134194431643541221811251957430484992000 :=
  by decide +kernel
private theorem block0_33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true] = 257043232139620008043515720022944435947752652800 :=
  by decide +kernel
private theorem block0_34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false] = 259675444573973810841648588464692063401437822976 :=
  by decide +kernel
private theorem block0_35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true] = -258761593008032068854376481124553437054909808640 :=
  by decide +kernel
private theorem block0_36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false] = 252817765376223573224422306703051032426904027136 :=
  by decide +kernel
private theorem block0_37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true] = -251930037358671966039792955283137781527648141312 :=
  by decide +kernel
private theorem block0_38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false] = -254600642190426691052604084852814870033370972160 :=
  by decide +kernel
private theorem block0_39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true] = 253701857315432586218237278036397183332723458048 :=
  by decide +kernel
private theorem block0_40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false] = 186752018411648051679986092738917852565716598784 :=
  by decide +kernel
private theorem block0_41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true] = -186485681962846327543459760283552757555742638080 :=
  by decide +kernel
private theorem block0_42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false] = -187517065469110671160086706195496790473572352000 :=
  by decide +kernel
private theorem block0_43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true] = 187238962243248802473205044591824986068442152960 :=
  by decide +kernel
private theorem block0_44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false] = -184808311452507201125055860838631353626658865152 :=
  by decide +kernel
private theorem block0_45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true] = 184554671768235326301338657409224360253324263424 :=
  by decide +kernel
private theorem block0_46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false] = 185630772742256803431663751605890895539381207040 :=
  by decide +kernel
private theorem block0_47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true] = -185365509552620921056653010302713645462087270400 :=
  by decide +kernel
private theorem block0_48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false] = 87073883375517984620899064490801816894072422400 :=
  by decide +kernel
private theorem block0_49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true] = -86682286035041643835050186273514305145012224000 :=
  by decide +kernel
private theorem block0_50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false] = -89624107802549833051069138825187557226657611776 :=
  by decide +kernel
private theorem block0_51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true] = 89225124900685261798062435338073438124580536320 :=
  by decide +kernel
private theorem block0_52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false] = -80831072639783112467552788648126802383293382656 :=
  by decide +kernel
private theorem block0_53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true] = 80425685593886953619688051518289348216741691392 :=
  by decide +kernel
private theorem block0_54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false] = 83500503978417568375893234383946374411678908416 :=
  by decide +kernel
private theorem block0_55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true] = -83087832740144739240263288031609844040416100352 :=
  by decide +kernel
private theorem block0_56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false] = -68119489208943916718225200128196920503271686144 :=
  by decide +kernel
private theorem block0_57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true] = 68306933160860318558370824760020484532123729920 :=
  by decide +kernel
private theorem block0_58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false] = 69483472189717446597495302332992146149883248640 :=
  by decide +kernel
private theorem block0_59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true] = -69663014849789543184822145037411887187566264320 :=
  by decide +kernel
private theorem block0_60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false] = 65507986036876831445473073959911198318099693568 :=
  by decide +kernel
private theorem block0_61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true] = -65679205411135758894572620731493903248956325888 :=
  by decide +kernel
private theorem block0_62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false] = -66994247469798999655410490518416263827884605440 :=
  by decide +kernel
private theorem block0_63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true] = 67157663705719658747876478423074060240525721600 :=
  by decide +kernel
private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 3519445627261263237452700291392518225920 := by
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
    block0_60, block0_61, block0_62, block0_63]
  decide +kernel
private theorem rowLengths1 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven1.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block1_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,false] = -105737358590283636363779023095359078400 :=
  by decide +kernel
private theorem block1_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,false,true] = -158532258918789318030491489278309171200 :=
  by decide +kernel
private theorem block1_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,false] = -12117391302275718514978304416796293201920 :=
  by decide +kernel
private theorem block1_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false,true,true] = -44358341938256493147067402890041446367232 :=
  by decide +kernel
private theorem block1_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,false] = 45505329371071654210429321744270743306240 :=
  by decide +kernel
private theorem block1_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,false,true] = -250639534760867624867784181833138217943040 :=
  by decide +kernel
private theorem block1_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,false] = 817061545817147902143968851292845208764416 :=
  by decide +kernel
private theorem block1_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true,true,true] = -593371349864931527989010139601792986513408 :=
  by decide +kernel
private theorem block1_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,false] = -38240671467523261445768906356924962765275136 :=
  by decide +kernel
private theorem block1_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,false,true] = 37987124150693715956539552089600839525597184 :=
  by decide +kernel
private theorem block1_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,false] = 44339395893097273250448555381995375092039680 :=
  by decide +kernel
private theorem block1_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false,true,true] = -43311418576792039067034978313346552640307200 :=
  by decide +kernel
private theorem block1_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,false] = 11148455936514060998556236660973841296654336 :=
  by decide +kernel
private theorem block1_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,false,true] = -12778371993405938356700222737026899251298304 :=
  by decide +kernel
private theorem block1_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,false] = -19099275620012334050394369529649946804879360 :=
  by decide +kernel
private theorem block1_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true,true,true] = 19971953252631085846929955106905907338936320 :=
  by decide +kernel
private theorem block1_16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,false] = 13974281334029981086793248273824422672990208000 :=
  by decide +kernel
private theorem block1_17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,false,true] = -14144974467284568117044616127182250775779737600 :=
  by decide +kernel
private theorem block1_18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,false] = -13957500223703878218540009316820708336527736832 :=
  by decide +kernel
private theorem block1_19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false,true,true] = 14122883666061368719601535481644209927639531520 :=
  by decide +kernel
private theorem block1_20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,false] = -12749771117655581425091672979570239001266749440 :=
  by decide +kernel
private theorem block1_21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,false,true] = 12941654038178979741065014093312889443351265280 :=
  by decide +kernel
private theorem block1_22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,false] = 12715543478836356528029601246605034517715484672 :=
  by decide +kernel
private theorem block1_23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true,true,true] = -12901956098704977364225439466881828228230545408 :=
  by decide +kernel
private theorem block1_24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,false] = -8431941406034917265931320175751554245049974784 :=
  by decide +kernel
private theorem block1_25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,false,true] = 8574284494745566364735072498137405071304949760 :=
  by decide +kernel
private theorem block1_26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,false] = 8471834824027303685678107754220686880496680960 :=
  by decide +kernel
private theorem block1_27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false,true,true] = -8609927709251650081735430037816745733495193600 :=
  by decide +kernel
private theorem block1_28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,false] = 7181017333746542269550820529226645715762020352 :=
  by decide +kernel
private theorem block1_29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,false,true] = -7339567266117542430975037294508583762008211456 :=
  by decide +kernel
private theorem block1_30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false] = -7204764866253239413300998667341353565605068800 :=
  by decide +kernel
private theorem block1_31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true] = 7358929260139006623777759261580971073213562880 :=
  by decide +kernel
private theorem block1_32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,false] = -272989321811582287261717282093505941566652416000 :=
  by decide +kernel
private theorem block1_33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,false,true] = 271997477606315269865443110377924263582000742400 :=
  by decide +kernel
private theorem block1_34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,false] = 274884199343344797908525469863242738976371507200 :=
  by decide +kernel
private theorem block1_35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false,true,true] = -273880056645998629744402958542432943991139860480 :=
  by decide +kernel
private theorem block1_36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,false] = 267673447907404767225219560303218344812064276480 :=
  by decide +kernel
private theorem block1_37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,false,true] = -266697150573779498192154805402635850238562140160 :=
  by decide +kernel
private theorem block1_38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,false] = -269617418937647675899203741675759283487247433728 :=
  by decide +kernel
private theorem block1_39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true,true,true] = 268628974369425170895640558715814751491330146304 :=
  by decide +kernel
private theorem block1_40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,false] = 200136879861746809291824239674277474945646723072 :=
  by decide +kernel
private theorem block1_41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,false,true] = -199793098944154406203964543029385432330800201728 :=
  by decide +kernel
private theorem block1_42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false] = -201084849919491898536636079013256319918827110400 :=
  by decide +kernel
private theorem block1_43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true] = 200728202745847658529869962274547708949356871680 :=
  by decide +kernel
private theorem block1_44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,false] = -198046354039958420556580053133946928820943585280 :=
  by decide +kernel
private theorem block1_45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,false,true] = 197715879241409818527354563762658956179044040704 :=
  by decide +kernel
private theorem block1_46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,false] = 199047363568814981836122687330267185068910837760 :=
  by decide +kernel
private theorem block1_47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true,true,true] = -198704171363211256595864731235992331190785802240 :=
  by decide +kernel
private theorem block1_48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,false] = 97113069432830094473421740393294591882900275200 :=
  by decide +kernel
private theorem block1_49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,false,true] = -96621507428419481170072765832597226834100224000 :=
  by decide +kernel
private theorem block1_50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,false] = -99765843200989843295869114586226203392733085696 :=
  by decide +kernel
private theorem block1_51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false,true,true] = 99265949192722876940369636417729114167081697280 :=
  by decide +kernel
private theorem block1_52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,false] = -90747159616533513543927385768742129128880209920 :=
  by decide +kernel
private theorem block1_53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,false,true] = 90242563736047597776443427957840295311515320320 :=
  by decide +kernel
private theorem block1_54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,false] = 93515756185733324096803490066757245672028635136 :=
  by decide +kernel
private theorem block1_55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true,true,true] = -93002935616257731154040726559030825854995267584 :=
  by decide +kernel
private theorem block1_56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,false] = -78009884994123401049121654141375600591103852544 :=
  by decide +kernel
private theorem block1_57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,false,true] = 78108500487982595988114047984770973775037464576 :=
  by decide +kernel
private theorem block1_58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,false] = 79491306613835361387050969431290199906336112640 :=
  by decide +kernel
private theorem block1_59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false,true,true] = -79581072650054278103548510750855014764374917120 :=
  by decide +kernel
private theorem block1_60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,false] = 75303800028546672769464770557672402113345355776 :=
  by decide +kernel
private theorem block1_61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,false,true] = -75386921323905150759894678110989786925726957568 :=
  by decide +kernel
private theorem block1_62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,false] = -76903959967807875572240812395151803939060449280 :=
  by decide +kernel
private theorem block1_63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true,true,true] = 76978335945355773896123567750417121765280972800 :=
  by decide +kernel
private theorem subtotal1 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven1 totalsOdd = 3515769881413190052648695057851959214080 := by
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
    block1_60, block1_61, block1_62, block1_63]
  decide +kernel
theorem spezia_permanent17 : (speziaMatrix 17).permanent = 3675745848073184804005233540559011840 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  change ryserTree (totalsEven0 ++ totalsOdd) (reflectedRows (prefixPairs ++ suffixPairs)) -
    ryserTree (listSubtract (totalsEven0 ++ totalsOdd) [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0])
      (reflectedRows (prefixPairs ++ suffixPairs)) = _
  rw [centerSub, ← evaluateReflected_correct _ _ _ rowLengths0,
    ← evaluateReflected_correct _ _ _ rowLengths1, subtotal0, subtotal1]
  decide +kernel
