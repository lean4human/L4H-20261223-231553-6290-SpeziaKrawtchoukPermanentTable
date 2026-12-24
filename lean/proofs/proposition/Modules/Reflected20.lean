import Target
import SplitFactored

private def rowIndex (i : Fin 20) : Fin 20 :=
  ([0,19,1,18,2,17,3,16,4,15,5,14,6,13,7,12,8,11,9,10] : List (Fin 20)).get (Fin.cast (by rfl) i)
private def colIndex (i : Fin 20) : Fin 20 :=
  ([0,2,4,6,8,10,12,14,16,18,1,3,5,7,9,11,13,15,17,19] : List (Fin 20)).get (Fin.cast (by rfl) i)
private noncomputable def rowsPerm : Equiv.Perm (Fin 20) := Equiv.ofBijective rowIndex (by decide +kernel)
private noncomputable def colsPerm : Equiv.Perm (Fin 20) := Equiv.ofBijective colIndex (by decide +kernel)
private def reordered : Matrix (Fin 20) (Fin 20) ℤ :=
  fun i j => speziaMatrix 20 (colIndex j) (rowIndex i)
private theorem permanent_reordered : reordered.permanent = (speziaMatrix 20).permanent := by
  change (((speziaMatrix 20).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

private def prefixPairs : List ParityPair := [
  ([1,171,3876,27132,75582,92378,50388,11628,969,19], [19,969,11628,50388,92378,75582,27132,3876,171,1]),
  ([1,135,2244,9996,11934,-4862,-13260,-5508,-663,-17], [17,663,5508,13260,4862,-11934,-9996,-2244,-135,-1]),
  ([1,103,1156,2380,-2210,-4862,884,2108,425,15], [15,425,2108,884,-4862,-2210,2380,1156,103,1]),
  ([1,75,484,-196,-1794,858,1300,-468,-247,-13], [13,247,468,-1300,-858,1794,196,-484,-75,-1]),
  ([1,51,116,-532,78,858,-572,-132,121,11], [11,121,-132,-572,858,78,-532,116,51,1]),
  ([1,31,-44,-196,494,-286,-156,204,-39,-9], [9,39,-204,156,286,-494,196,44,-31,-1]),
  ([1,15,-76,92,78,-286,260,-84,-7,7], [7,-7,-84,260,-286,78,92,-76,15,1])
]
private def suffixPairs : List ParityPair := [
  ([1,3,-44,140,-210,154,-28,-36,25,-5], [5,-25,36,28,-154,210,-140,44,-3,-1]),
  ([1,-5,4,28,-98,154,-140,76,-23,3], [3,-23,76,-140,154,-98,28,4,-5,1]),
  ([1,-9,36,-84,126,-126,84,-36,9,-1], [1,-9,36,-84,126,-126,84,-36,9,-1])
]
private def totalsOdd : List ℤ := [0,0,0,0,0,0,0,0,0,0]
private def totalsEven0 : List ℤ := [20,1140,15504,77520,167960,167960,77520,15504,1140,20]

private theorem matrixRows : (List.finRange 20).map (fun i => List.ofFn (reordered i)) =
    reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : (reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 20 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private def blockFlags : List (List Bool) := [[false,false,false,false,false,false,false],[false,false,false,false,false,false,true],[false,false,false,false,false,true,false],[false,false,false,false,false,true,true],[false,false,false,false,true,false,false],[false,false,false,false,true,false,true],[false,false,false,false,true,true,false],[false,false,false,false,true,true,true],[false,false,false,true,false,false,false],[false,false,false,true,false,false,true],[false,false,false,true,false,true,false],[false,false,false,true,false,true,true],[false,false,false,true,true,false,false],[false,false,false,true,true,false,true],[false,false,false,true,true,true,false],[false,false,false,true,true,true,true],[false,false,true,false,false,false,false],[false,false,true,false,false,false,true],[false,false,true,false,false,true,false],[false,false,true,false,false,true,true],[false,false,true,false,true,false,false],[false,false,true,false,true,false,true],[false,false,true,false,true,true,false],[false,false,true,false,true,true,true],[false,false,true,true,false,false,false],[false,false,true,true,false,false,true],[false,false,true,true,false,true,false],[false,false,true,true,false,true,true],[false,false,true,true,true,false,false],[false,false,true,true,true,false,true],[false,false,true,true,true,true,false],[false,false,true,true,true,true,true],[false,true,false,false,false,false,false],[false,true,false,false,false,false,true],[false,true,false,false,false,true,false],[false,true,false,false,false,true,true],[false,true,false,false,true,false,false],[false,true,false,false,true,false,true],[false,true,false,false,true,true,false],[false,true,false,false,true,true,true],[false,true,false,true,false,false,false],[false,true,false,true,false,false,true],[false,true,false,true,false,true,false],[false,true,false,true,false,true,true],[false,true,false,true,true,false,false],[false,true,false,true,true,false,true],[false,true,false,true,true,true,false],[false,true,false,true,true,true,true],[false,true,true,false,false,false,false],[false,true,true,false,false,false,true],[false,true,true,false,false,true,false],[false,true,true,false,false,true,true],[false,true,true,false,true,false,false],[false,true,true,false,true,false,true],[false,true,true,false,true,true,false],[false,true,true,false,true,true,true],[false,true,true,true,false,false,false],[false,true,true,true,false,false,true],[false,true,true,true,false,true,false],[false,true,true,true,false,true,true],[false,true,true,true,true,false,false],[false,true,true,true,true,false,true],[false,true,true,true,true,true,false],[false,true,true,true,true,true,true],[true,false,false,false,false,false,false],[true,false,false,false,false,false,true],[true,false,false,false,false,true,false],[true,false,false,false,false,true,true],[true,false,false,false,true,false,false],[true,false,false,false,true,false,true],[true,false,false,false,true,true,false],[true,false,false,false,true,true,true],[true,false,false,true,false,false,false],[true,false,false,true,false,false,true],[true,false,false,true,false,true,false],[true,false,false,true,false,true,true],[true,false,false,true,true,false,false],[true,false,false,true,true,false,true],[true,false,false,true,true,true,false],[true,false,false,true,true,true,true],[true,false,true,false,false,false,false],[true,false,true,false,false,false,true],[true,false,true,false,false,true,false],[true,false,true,false,false,true,true],[true,false,true,false,true,false,false],[true,false,true,false,true,false,true],[true,false,true,false,true,true,false],[true,false,true,false,true,true,true],[true,false,true,true,false,false,false],[true,false,true,true,false,false,true],[true,false,true,true,false,true,false],[true,false,true,true,false,true,true],[true,false,true,true,true,false,false],[true,false,true,true,true,false,true],[true,false,true,true,true,true,false],[true,false,true,true,true,true,true],[true,true,false,false,false,false,false],[true,true,false,false,false,false,true],[true,true,false,false,false,true,false],[true,true,false,false,false,true,true],[true,true,false,false,true,false,false],[true,true,false,false,true,false,true],[true,true,false,false,true,true,false],[true,true,false,false,true,true,true],[true,true,false,true,false,false,false],[true,true,false,true,false,false,true],[true,true,false,true,false,true,false],[true,true,false,true,false,true,true],[true,true,false,true,true,false,false],[true,true,false,true,true,false,true],[true,true,false,true,true,true,false],[true,true,false,true,true,true,true],[true,true,true,false,false,false,false],[true,true,true,false,false,false,true],[true,true,true,false,false,true,false],[true,true,true,false,false,true,true],[true,true,true,false,true,false,false],[true,true,true,false,true,false,true],[true,true,true,false,true,true,false],[true,true,true,false,true,true,true],[true,true,true,true,false,false,false],[true,true,true,true,false,false,true],[true,true,true,true,false,true,false],[true,true,true,true,false,true,true],[true,true,true,true,true,false,false],[true,true,true,true,true,false,true],[true,true,true,true,true,true,false],[true,true,true,true,true,true,true]]
private theorem blockFlags_ok : decisions prefixPairs.length = blockFlags := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem block0_0 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,false] = 22477366757164797633312106534704785360977315976066367488 :=
  by decide +kernel
private theorem block0_1 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,false,true] = 53861793319062123933312664649959565386773335915595038720 :=
  by decide +kernel
private theorem block0_2 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,false] = 631708986095737369663364978963971941727609695395767123968 :=
  by decide +kernel
private theorem block0_3 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,false,true,true] = -3153362131014057105305393851544878430452266327686114181120 :=
  by decide +kernel
private theorem block0_4 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,false] = -251702236813145948690852928635158407573471843314237964288 :=
  by decide +kernel
private theorem block0_5 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,false,true] = 11739266967401616430034609595933866763448423662659164962816 :=
  by decide +kernel
private theorem block0_6 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,false] = -39616799190532135048447144274885813320583260372954905575424 :=
  by decide +kernel
private theorem block0_7 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,false,true,true,true] = 29633478840533853563042909767789268007081649175302911295488 :=
  by decide +kernel
private theorem block0_8 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,false] = 505756483560540022365970318927098647518382465549274735181824 :=
  by decide +kernel
private theorem block0_9 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,false,true] = -482925242499854950409888253586522602742480511300664060542976 :=
  by decide +kernel
private theorem block0_10 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,false] = -550079906977304072876125669196302863512373245064698218414080 :=
  by decide +kernel
private theorem block0_11 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,false,true,true] = 530603989161724176061065991444270127031713501036506377093120 :=
  by decide +kernel
private theorem block0_12 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,false] = -255276726058954946724561775020828187108471291321297156440064 :=
  by decide +kernel
private theorem block0_13 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,false,true] = 228181472648510700416651677373265978123148127509688245813248 :=
  by decide +kernel
private theorem block0_14 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,false] = 344296012171720059911705162983267501822838640936180391084032 :=
  by decide +kernel
private theorem block0_15 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,false,true,true,true,true] = -319589398326958398800759340688603935669024450393910284386304 :=
  by decide +kernel
private theorem block0_16 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,false] = -4609939247195282715013293060258568374131185537076231416053760 :=
  by decide +kernel
private theorem block0_17 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,false,true] = 4515864561863388016156278826782805818048010414635448012898304 :=
  by decide +kernel
private theorem block0_18 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,false] = 4495997849057096915160131088740606152934200937973609419243520 :=
  by decide +kernel
private theorem block0_19 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,false,true,true] = -4411408648433316202568630351855070946638040240016305466376192 :=
  by decide +kernel
private theorem block0_20 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,false] = 5948829077555160157653094156486067614240045998471364634214400 :=
  by decide +kernel
private theorem block0_21 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,false,true] = -5840512355617990810477609848044762158141741269387624201584640 :=
  by decide +kernel
private theorem block0_22 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,false] = -5848553157441633790027595692208154250750410839253965183385600 :=
  by decide +kernel
private theorem block0_23 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,false,true,true,true] = 5750447936005460457962321520285825636248395188166727005372416 :=
  by decide +kernel
private theorem block0_24 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,false] = 2824593692720490332398288281743293316586758220769096120664064 :=
  by decide +kernel
private theorem block0_25 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,false,true] = -2727956937144713898190431491331540061356914598463076424482816 :=
  by decide +kernel
private theorem block0_26 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,false] = -2504546363893365090214145130243390704715428624383621245960192 :=
  by decide +kernel
private theorem block0_27 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,false,true,true] = 2416698664390035385232208800494349691580385179810040735858688 :=
  by decide +kernel
private theorem block0_28 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,false] = -4768111810544874436413031111789964689771748577538858803003392 :=
  by decide +kernel
private theorem block0_29 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,false,true] = 4650483959617772841446784705093729140849155755214415176138752 :=
  by decide +kernel
private theorem block0_30 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,false] = 4457596128977443036452327145209948275778158303339146792402944 :=
  by decide +kernel
private theorem block0_31 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,false,true,true,true,true,true] = -4349509006002304523489666601713114423925024452450161445044224 :=
  by decide +kernel
private theorem block0_32 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,false] = 2427280490446618597648855929087634280163054018990303887367340032 :=
  by decide +kernel
private theorem block0_33 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,false,true] = -2427961932752524600495789547002679408333822081932642928216244224 :=
  by decide +kernel
private theorem block0_34 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,false] = -2399652314308537638791253738726810321608424910223166296580685824 :=
  by decide +kernel
private theorem block0_35 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,false,true,true] = 2400164354884959315685928269528548120832763189394762667187503104 :=
  by decide +kernel
private theorem block0_36 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,false] = -2379976282620821570893598354836493239991480839650357979153170432 :=
  by decide +kernel
private theorem block0_37 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,false,true] = 2380904376889193649014239009243516320661460196659714235612266496 :=
  by decide +kernel
private theorem block0_38 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,false] = 2350913832901642319214844546666156516639348334220975730140905472 :=
  by decide +kernel
private theorem block0_39 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,false,true,true,true] = -2351671847269937043173270043251928073492726495800979997646127104 :=
  by decide +kernel
private theorem block0_40 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,false] = -2559438205370596186828785116829356866613201804706495071181078528 :=
  by decide +kernel
private theorem block0_41 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,false,true] = 2558893172856918191813655017590866748296236532721140481092747264 :=
  by decide +kernel
private theorem block0_42 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,false] = 2535541522904682565126223751659462860548001505524802274705014784 :=
  by decide +kernel
private theorem block0_43 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,false,true,true] = -2534830504116019168022771885816721307282709192479829249778253824 :=
  by decide +kernel
private theorem block0_44 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,false] = 2518240277224059724185212319419720210127952019892449895105167360 :=
  by decide +kernel
private theorem block0_45 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,false,true] = -2517953841087386446673022936294133693154016859289373203723452416 :=
  by decide +kernel
private theorem block0_46 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,false] = -2492901965864350820321729848943191595606291487954527870257201152 :=
  by decide +kernel
private theorem block0_47 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,false,true,true,true,true] = 2492448832705594297124411721624900466848609898262057728478281728 :=
  by decide +kernel
private theorem block0_48 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,false] = -4416443848802757317483822403623317727030689250626338797628948480 :=
  by decide +kernel
private theorem block0_49 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,false,true] = 4427946720914417579744550662062221182955564829939310802247876608 :=
  by decide +kernel
private theorem block0_50 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,false] = 4369956132721399877479488063084453583062548168682889135691661312 :=
  by decide +kernel
private theorem block0_51 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,false,true,true] = -4381275596144996568917762500573711736194662116758417839369486336 :=
  by decide +kernel
private theorem block0_52 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,false] = 4391401739399014794386408847690165982131154295225425772087869440 :=
  by decide +kernel
private theorem block0_53 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,false,true] = -4403171252701887736098659924717926356075811866644882369565163520 :=
  by decide +kernel
private theorem block0_54 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,false] = -4343570933055716779938965601581980230885584028132580369681612800 :=
  by decide +kernel
private theorem block0_55 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,false,true,true,true] = 4355156598084749229964915552935251938529537717891256204184780800 :=
  by decide +kernel
private theorem block0_56 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,false] = 4549772459295211165394161857929635284722200425671127659710513152 :=
  by decide +kernel
private theorem block0_57 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,false,true] = -4560588076780754217003070347426500110436138721489901204027736064 :=
  by decide +kernel
private theorem block0_58 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,false] = -4506508293224337951404717981187818009118334692020830420441497600 :=
  by decide +kernel
private theorem block0_59 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,false,true,true] = 4517143741442142780742456038666696780347630811290982877841326080 :=
  by decide +kernel
private theorem block0_60 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,false] = -4531236315793413993484142828529917591385595808575067702301818880 :=
  by decide +kernel
private theorem block0_61 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,false,true] = 4542329911001957403052547768114594268545053591517095440936861696 :=
  by decide +kernel
private theorem block0_62 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,false] = 4486620687879162329057441032365702287667431805909880380976005120 :=
  by decide +kernel
private theorem block0_63 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [false,true,true,true,true,true,true] = -4497533641604627773902680865920855346195651134690963946064576512 :=
  by decide +kernel
private theorem block0_64 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,false] = -286454821975126071858192551774453961303519695864180383255225171968 :=
  by decide +kernel
private theorem block0_65 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,false,true] = 287095167812582446444702942146704707693612178375013711645868294144 :=
  by decide +kernel
private theorem block0_66 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,false] = 286911416762635734549474885032437346954590062975182684859584741376 :=
  by decide +kernel
private theorem block0_67 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,false,true,true] = -287551452408471952899606885623005447792988448506870750016008355840 :=
  by decide +kernel
private theorem block0_68 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,false] = 283255364409007514581050714409192554775219870642980028335117041664 :=
  by decide +kernel
private theorem block0_69 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,false,true] = -283898935309792299142538665167902462693800290177629089702789251072 :=
  by decide +kernel
private theorem block0_70 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,false] = -283714967005139645757468808267297915287877916427697260941581221888 :=
  by decide +kernel
private theorem block0_71 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,false,true,true,true] = 284358231762947750348041717121773261101858562424497478664437366784 :=
  by decide +kernel
private theorem block0_72 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,false] = 311654636379614876371927397012086886503058385632526442392648155136 :=
  by decide +kernel
private theorem block0_73 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,false,true] = -312293442344043967717507844793343499099570528065178342952359952384 :=
  by decide +kernel
private theorem block0_74 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,false] = -312106624139377799364445809888663312140529431193716518503787266048 :=
  by decide +kernel
private theorem block0_75 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,false,true,true] = 312745149795277199373641046196800715149097886426379177121145683968 :=
  by decide +kernel
private theorem block0_76 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,false] = -308429041349831448833452942856380084291973362851762608088524259328 :=
  by decide +kernel
private theorem block0_77 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,false,true] = 309071046188622990934488866530632430373121440341628944877988347904 :=
  by decide +kernel
private theorem block0_78 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,false] = 308883974714543478027586314003141914554802368208986421088831406080 :=
  by decide +kernel
private theorem block0_79 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,false,true,true,true,true] = -309525703287638649500761093143071718101334864255637924009859874816 :=
  by decide +kernel
private theorem block0_80 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,false] = 82648995897804464522183913639543109458812009496572254673090641920 :=
  by decide +kernel
private theorem block0_81 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,false,true] = -83328315731923232903784856262467341799445913632602892778086596608 :=
  by decide +kernel
private theorem block0_82 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,false] = -83080767553522210618411154458359299410926781404384935692185108480 :=
  by decide +kernel
private theorem block0_83 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,false,true,true] = 83759801279561690236670010949381360183499501676212363672823005184 :=
  by decide +kernel
private theorem block0_84 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,false] = -79389333986870780669571880472124421659361884297503732462807678976 :=
  by decide +kernel
private theorem block0_85 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,false,true] = 80071740871020803919292270276330669143009053986586151919474966528 :=
  by decide +kernel
private theorem block0_86 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,false] = 79824330705319575949780420476664223221096775075981807544761843712 :=
  by decide +kernel
private theorem block0_87 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,false,true,true,true] = -80506455527790256773867270868351551487176295344296608035193749504 :=
  by decide +kernel
private theorem block0_88 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,false] = -108027946173646370985560029321719065355099675868430632212485898240 :=
  by decide +kernel
private theorem block0_89 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,false,true] = 108706091948527092359400838443263358177791996169166904473417678848 :=
  by decide +kernel
private theorem block0_90 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,false] = 108455038892700512940092651254904878292274597871359114425634127872 :=
  by decide +kernel
private theorem block0_91 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,false,true,true] = -109132928397112297818132710580312169637081559925960484427933941760 :=
  by decide +kernel
private theorem block0_92 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,false] = 104741627450167834591332981646636668329672680144028884731873460224 :=
  by decide +kernel
private theorem block0_93 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,false,true] = -105422834148852835951415749921494134311488905921780696800341000192 :=
  by decide +kernel
private theorem block0_94 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,false] = -105171883531315774811937352999681527810343313901014967360342196224 :=
  by decide +kernel
private theorem block0_95 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,false,true,true,true,true,true] = 105852838000141023386479401222934110245201706848771463737763692544 :=
  by decide +kernel
private theorem block0_96 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,false] = 332033730452311342600283578128160805106119347871826246264439177216 :=
  by decide +kernel
private theorem block0_97 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,false,true] = -332567879587370835986388045414628289566562778200056493783702831104 :=
  by decide +kernel
private theorem block0_98 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,false] = -332337389847790120175909109057904253269214012475116881076872544256 :=
  by decide +kernel
private theorem block0_99 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,false,true,true] = 332871271195626310896802854202216943047769672365102859849538994176 :=
  by decide +kernel
private theorem block0_100 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,false] = -328443944883329591696880260946834281891993387703127353694063951872 :=
  by decide +kernel
private theorem block0_101 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,false,true] = 328982519881405681057321683287713497500080632979066666935782473728 :=
  by decide +kernel
private theorem block0_102 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,false] = 328747285332282550667413211237159620115536604233859172804493049856 :=
  by decide +kernel
private theorem block0_103 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,false,true,true,true] = -329285596548047975269178126682135665474508536402532905797017403392 :=
  by decide +kernel
private theorem block0_104 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,false] = -355321049096240348816539763450052822316819924454236499915959173120 :=
  by decide +kernel
private theorem block0_105 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,false,true] = 355852485541803971899855294538283875943375974477421179009614479360 :=
  by decide +kernel
private theorem block0_106 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,false] = 355608239454997892727671875975627596208282383535913314394201653248 :=
  by decide +kernel
private theorem block0_107 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,false,true,true] = -356139437923376560387525232852422777034058515577290636955073118208 :=
  by decide +kernel
private theorem block0_108 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,false] = 351726939736472048575156814968612113162389687855330429738938269696 :=
  by decide +kernel
private theorem block0_109 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,false,true] = -352262776002193653725381370070681760113705176240373079796835418112 :=
  by decide +kernel
private theorem block0_110 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,false] = -352013751549951187382455952244107225347968310660168115342322696192 :=
  by decide +kernel
private theorem block0_111 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,false,true,true,true,true] = 352549353839545995547829363993407046540014877504809984545616035840 :=
  by decide +kernel
private theorem block0_112 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,false] = -141563473511923527355431881401055536054284709980726575640728305664 :=
  by decide +kernel
private theorem block0_113 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,false,true] = 142187463606876350396815689326276093912196854221526123309602701312 :=
  by decide +kernel
private theorem block0_114 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,false] = 141820680907420261546411381599720865337446643570388604951455596544 :=
  by decide +kernel
private theorem block0_115 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,false,true,true] = -142444429536887539961571985379593598534032940905520570678894395392 :=
  by decide +kernel
private theorem block0_116 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,false] = 138119075712968177710058617899935522112608172389755779969217200128 :=
  by decide +kernel
private theorem block0_117 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,false,true] = -138747326366961893480759454419861402215677778728024451761198596096 :=
  by decide +kernel
private theorem block0_118 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,false] = -138376216436550384310343545254032255708106911528907354573996294144 :=
  by decide +kernel
private theorem block0_119 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,false,true,true,true] = 139004229620708563391912360660925190305977515099409884139659198464 :=
  by decide +kernel
private theorem block0_120 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,false] = 166495926067429607834669953432007048281789115122545876914493456384 :=
  by decide +kernel
private theorem block0_121 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,false,true] = -167117543857697068204496942436917206150095229081838499342887944192 :=
  by decide +kernel
private theorem block0_122 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,false] = -166736644776319631157927327523573292833406646463191821224796749824 :=
  by decide +kernel
private theorem block0_123 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,false,true,true] = 167358050901364030720601100900746279013589919428635611200808288256 :=
  by decide +kernel
private theorem block0_124 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,false] = -163046876507182224981632298613541174159461886338329919587799269376 :=
  by decide +kernel
private theorem block0_125 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,false,true] = 163672728853580220659641742302320482690942702703526500475556855808 :=
  by decide +kernel
private theorem block0_126 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,false] = 163287469312654911709994540933523589004224425953357945896691564544 :=
  by decide +kernel
private theorem block0_127 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven0 totalsOdd [true,true,true,true,true,true,true] = -163913113985648186721729858548358629700299079590486611049431695360 :=
  by decide +kernel
private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 7627800343162470610551615645522436123639409213964288 := by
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
theorem spezia_permanent20 : (speziaMatrix 20).permanent = 7627800343162470610551615645522436123639409213964288 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  rw [← evaluateReflected_correct _ _ _ rowLengths0, subtotal0]
