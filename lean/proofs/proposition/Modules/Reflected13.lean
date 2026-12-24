import Target
import SplitFactored

private def rowIndex (i : Fin 13) : Fin 13 :=
  ([6,0,12,1,11,2,10,3,9,4,8,5,7] : List (Fin 13)).get (Fin.cast (by rfl) i)
private def colIndex (i : Fin 13) : Fin 13 :=
  ([0,2,4,6,8,10,12,1,3,5,7,9,11] : List (Fin 13)).get (Fin.cast (by rfl) i)
private noncomputable def rowsPerm : Equiv.Perm (Fin 13) := Equiv.ofBijective rowIndex (by decide +kernel)
private noncomputable def colsPerm : Equiv.Perm (Fin 13) := Equiv.ofBijective colIndex (by decide +kernel)
private def reordered : Matrix (Fin 13) (Fin 13) ℤ :=
  fun i j => speziaMatrix 13 (colIndex j) (rowIndex i)
private theorem permanent_reordered : reordered.permanent = (speziaMatrix 13).permanent := by
  change (((speziaMatrix 13).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

private def prefixPairs : List ParityPair := [
  ([1,66,495,924,495,66,1], [12,220,792,792,220,12]),
  ([1,44,165,0,-165,-44,-1], [10,110,132,-132,-110,-10]),
  ([1,26,15,-84,15,26,1], [8,40,-48,-48,40,8]),
  ([1,12,-27,0,27,-12,-1], [6,2,-36,36,-2,-6])
]
private def suffixPairs : List ParityPair := [
  ([1,2,-17,28,-17,2,1], [4,-12,8,8,-12,4]),
  ([1,-4,5,0,-5,4,-1], [2,-10,20,-20,10,-2])
]
private def totalsOdd : List ℤ := [0,0,0,0,0,0]
private def totalsEven0 : List ℤ := [13,286,1287,1716,715,78,1]
private def totalsEven1 : List ℤ := [12,292,1272,1736,700,84,0]

private theorem matrixRows : (List.finRange 13).map (fun i => List.ofFn (reordered i)) =
    [1,-6,15,-20,15,-6,1,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : ([1,-6,15,-20,15,-6,1,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 13 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem centerSub :
    listSubtract (totalsEven0 ++ totalsOdd) [1,-6,15,-20,15,-6,1,0,0,0,0,0,0] = totalsEven1 ++ totalsOdd :=
  by decide +kernel
private def blockFlags : List (List Bool) := [[false,false,false,false],[false,false,false,true],[false,false,true,false],[false,false,true,true],[false,true,false,false],[false,true,false,true],[false,true,true,false],[false,true,true,true],[true,false,false,false],[true,false,false,true],[true,false,true,false],[true,false,true,true],[true,true,false,false],[true,true,false,true],[true,true,true,false],[true,true,true,true]]
private theorem blockFlags_ok : decisions prefixPairs.length = blockFlags := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block0_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false] = -3324728175389891887104 :=
  by decide +kernel
private theorem block0_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true] = -29415056188281123241984 :=
  by decide +kernel
private theorem block0_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false] = -91364583541198628585472 :=
  by decide +kernel
private theorem block0_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true] = 121133185325745114710016 :=
  by decide +kernel
private theorem block0_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false] = -5790305131269525633761280 :=
  by decide +kernel
private theorem block0_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true] = 6201232329293797921914880 :=
  by decide +kernel
private theorem block0_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false] = 6398369621391315283476480 :=
  by decide +kernel
private theorem block0_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true] = -6799029750205170724110336 :=
  by decide +kernel
private theorem block0_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false] = -27233621396038282618339328 :=
  by decide +kernel
private theorem block0_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true] = 27252769810180004930125824 :=
  by decide +kernel
private theorem block0_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false] = 26648158837482811157381120 :=
  by decide +kernel
private theorem block0_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true] = -26694036222347399651131392 :=
  by decide +kernel
private theorem block0_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false] = 19155478681938990131576832 :=
  by decide +kernel
private theorem block0_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true] = -19175551341689137457528832 :=
  by decide +kernel
private theorem block0_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false] = -19387000666856298425352192 :=
  by decide +kernel
private theorem block0_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true] = 19431690392790620178481152 :=
  by decide +kernel
private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 5183982092600563728384 := by
  rw [evaluateReflected_blocks, blockFlags_ok]
  simp only [blockFlags, List.map_cons, List.map_nil,
    block0_0, block0_1, block0_2, block0_3, block0_4, block0_5,
    block0_6, block0_7, block0_8, block0_9, block0_10, block0_11,
    block0_12, block0_13, block0_14, block0_15]
  decide +kernel
private theorem rowLengths1 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven1.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block1_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,false] = -1672969989767066812416 :=
  by decide +kernel
private theorem block1_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,false,true] = -21210886454981371101184 :=
  by decide +kernel
private theorem block1_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,false] = -29743585747760605822976 :=
  by decide +kernel
private theorem block1_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,false,true,true] = 50461483273149600497664 :=
  by decide +kernel
private theorem block1_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,false] = -6498072924381669933711360 :=
  by decide +kernel
private theorem block1_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,false,true] = 6915869651467645361848320 :=
  by decide +kernel
private theorem block1_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,false] = 7028527616823404550684672 :=
  by decide +kernel
private theorem block1_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true] = -7437089654997437695131648 :=
  by decide +kernel
private theorem block1_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,false] = -29614652640763049311993856 :=
  by decide +kernel
private theorem block1_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,false,true] = 29600670156717749390278656 :=
  by decide +kernel
private theorem block1_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false] = 29028413438805395797704704 :=
  by decide +kernel
private theorem block1_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,true] = -29041602647603794499600384 :=
  by decide +kernel
private theorem block1_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,false] = 21247796659544260803035136 :=
  by decide +kernel
private theorem block1_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,false,true] = -21243068939656268492046336 :=
  by decide +kernel
private theorem block1_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,false] = -21445468754039157930590208 :=
  by decide +kernel
private theorem block1_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,true,true,true] = 21465735260209055866552320 :=
  by decide +kernel
private theorem subtotal1 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven1 totalsOdd = 4891263206774463791104 := by
  rw [evaluateReflected_blocks, blockFlags_ok]
  simp only [blockFlags, List.map_cons, List.map_nil,
    block1_0, block1_1, block1_2, block1_3, block1_4, block1_5,
    block1_6, block1_7, block1_8, block1_9, block1_10, block1_11,
    block1_12, block1_13, block1_14, block1_15]
  decide +kernel
theorem spezia_permanent13 : (speziaMatrix 13).permanent = 292718885826099937280 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  change ryserTree (totalsEven0 ++ totalsOdd) (reflectedRows (prefixPairs ++ suffixPairs)) -
    ryserTree (listSubtract (totalsEven0 ++ totalsOdd) [1,-6,15,-20,15,-6,1,0,0,0,0,0,0])
      (reflectedRows (prefixPairs ++ suffixPairs)) = _
  rw [centerSub, ← evaluateReflected_correct _ _ _ rowLengths0,
    ← evaluateReflected_correct _ _ _ rowLengths1, subtotal0, subtotal1]
  decide +kernel
