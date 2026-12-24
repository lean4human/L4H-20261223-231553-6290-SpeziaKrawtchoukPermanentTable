import Target
import RyserSplit

private def firstRows : List (List ℤ) := [
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [15,13,11,9,7,5,3,1,-1,-3,-5,-7,-9,-11,-13,-15],
  [105,77,53,33,17,5,-3,-7,-7,-3,5,17,33,53,77,105],
  [455,273,143,57,7,-15,-17,-7,7,17,15,-7,-57,-143,-273,-455],
  [1365,637,221,21,-43,-35,-3,21,21,-3,-35,-43,21,221,637,1365],
  [3003,1001,143,-99,-77,1,39,21,-21,-39,-1,77,99,-143,-1001,-3003]
]

private def lastRows : List (List ℤ) := [
  [5005,1001,-143,-187,-11,65,25,-35,-35,25,65,-11,-187,-143,1001,5005],
  [6435,429,-429,-99,99,45,-45,-35,35,45,-45,-99,99,429,-429,-6435],
  [6435,-429,-429,99,99,-45,-45,35,35,-45,-45,99,99,-429,-429,6435],
  [5005,-1001,-143,187,-11,-65,25,35,-35,-25,65,11,-187,143,1001,-5005],
  [3003,-1001,143,99,-77,-1,39,-21,-21,39,-1,-77,99,143,-1001,3003],
  [1365,-637,221,-21,-43,35,-3,-21,21,3,-35,43,21,-221,637,-1365],
  [455,-273,143,-57,7,15,-17,7,7,-17,15,7,-57,143,-273,455],
  [105,-77,53,-33,17,-5,-3,7,-7,3,5,-17,33,-53,77,-105],
  [15,-13,11,-9,7,-5,3,-1,-1,3,-5,7,-9,11,-13,15],
  [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1]
]

private def totals : List ℤ := [32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private theorem matrixRows :
    (List.finRange 16).map (fun i => List.ofFn ((speziaMatrix 16) i)) = firstRows ++ lastRows := by
  decide +kernel

private theorem initialTotals : (firstRows ++ lastRows).foldl (List.zipWith (· + ·))
    (List.replicate 16 0) = totals := by
  decide +kernel

private def partialTotals0 : List ℤ := [32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem branch0 : ryserTree partialTotals0 lastRows = -175877885828708487635079864647990784 := by
  decide +kernel

private def partialTotals1 : List ℤ := [29765,-1001,-143,99,77,-1,-39,-21,21,39,1,-77,-99,143,1001,3003]
private theorem branch1 : ryserTree partialTotals1 lastRows = 50502376705385316173218531001654784 := by
  decide +kernel

private def partialTotals2 : List ℤ := [31403,-637,-221,-21,43,35,3,-21,-21,3,35,43,-21,-221,-637,-1365]
private theorem branch2 : ryserTree partialTotals2 lastRows = -22741430632646715520794333021037056 := by
  decide +kernel

private def partialTotals3 : List ℤ := [28400,-1638,-364,78,120,34,-36,-42,0,42,36,-34,-120,-78,364,1638]
private theorem branch3 : ryserTree partialTotals3 lastRows = 224696591038261255503095741691757056 := by
  decide +kernel

private def partialTotals4 : List ℤ := [32313,-273,-143,-57,-7,15,17,7,-7,-17,-15,7,57,143,273,455]
private theorem branch4 : ryserTree partialTotals4 lastRows = -216437880131472418934359648188744192 := by
  decide +kernel

private def partialTotals5 : List ℤ := [29310,-1274,-286,42,70,14,-22,-14,14,22,-14,-70,-42,286,1274,3458]
private theorem branch5 : ryserTree partialTotals5 lastRows = 32630337092854806835272480923656704 := by
  decide +kernel

private def partialTotals6 : List ℤ := [30948,-910,-364,-78,36,50,20,-14,-28,-14,20,50,36,-78,-364,-910]
private theorem branch6 : ryserTree partialTotals6 lastRows = -101375991570359160338282555936890368 := by
  decide +kernel

private def partialTotals7 : List ℤ := [27945,-1911,-507,21,113,49,-19,-35,-7,25,21,-27,-63,65,637,2093]
private theorem branch7 : ryserTree partialTotals7 lastRows = 126145423405298753370239862706699776 := by
  decide +kernel

private def partialTotals8 : List ℤ := [32663,-77,-53,-33,-17,-5,3,7,7,3,-5,-17,-33,-53,-77,-105]
private theorem branch8 : ryserTree partialTotals8 lastRows = -166242043713312073736810638522630656 := by
  decide +kernel

private def partialTotals9 : List ℤ := [29660,-1078,-196,66,60,-6,-36,-14,28,42,-4,-94,-132,90,924,2898]
private theorem branch9 : ryserTree partialTotals9 lastRows = 54946897780135762472869208437744128 := by
  decide +kernel

private def partialTotals10 : List ℤ := [31298,-714,-274,-54,26,30,6,-14,-14,6,30,26,-54,-274,-714,-1470]
private theorem branch10 : ryserTree partialTotals10 lastRows = -16309921667823577477681880419769856 := by
  decide +kernel

private def partialTotals11 : List ℤ := [28295,-1715,-417,45,103,29,-33,-35,7,45,31,-51,-153,-131,287,1533]
private theorem branch11 : ryserTree partialTotals11 lastRows = 211434722762874268255287630732197376 := by
  decide +kernel

private def partialTotals12 : List ℤ := [32208,-350,-196,-90,-24,10,20,14,0,-14,-20,-10,24,90,196,350]
private theorem branch12 : ryserTree partialTotals12 lastRows = -218783450728632806154198756495883776 := by
  decide +kernel

private def partialTotals13 : List ℤ := [29205,-1351,-339,9,53,9,-19,-7,21,25,-19,-87,-75,233,1197,3353]
private theorem branch13 : ryserTree partialTotals13 lastRows = 19855489517074035560820299004354048 := by
  decide +kernel

private def partialTotals14 : List ℤ := [30843,-987,-417,-111,19,45,23,-7,-21,-11,15,33,3,-131,-441,-1015]
private theorem branch14 : ryserTree partialTotals14 lastRows = -90449676466435423668276594843492864 := by
  decide +kernel

private def partialTotals15 : List ℤ := [27840,-1988,-560,-12,96,44,-16,-28,0,28,16,-44,-96,12,560,1988]
private theorem branch15 : ryserTree partialTotals15 lastRows = 114492213269416688697171554489074176 := by
  decide +kernel

private def partialTotals16 : List ℤ := [32753,-13,-11,-9,-7,-5,-3,-1,1,3,5,7,9,11,13,15]
private theorem branch16 : ryserTree partialTotals16 lastRows = -149139889420893285169109521426358784 := by
  decide +kernel

private def partialTotals17 : List ℤ := [29750,-1014,-154,90,70,-6,-42,-22,22,42,6,-70,-90,154,1014,3018]
private theorem branch17 : ryserTree partialTotals17 lastRows = 64581745838276193585359569142923776 := by
  decide +kernel

private def partialTotals18 : List ℤ := [31388,-650,-232,-30,36,30,0,-22,-20,6,40,50,-12,-210,-624,-1350]
private theorem branch18 : ryserTree partialTotals18 lastRows = -14159415936956788625018318811987456 := by
  decide +kernel

private def partialTotals19 : List ℤ := [28385,-1651,-375,69,113,29,-39,-43,1,45,41,-27,-111,-67,377,1653]
private theorem branch19 : ryserTree partialTotals19 lastRows = 229858467771567864237753751410335232 := by
  decide +kernel

private def partialTotals20 : List ℤ := [32298,-286,-154,-66,-14,10,14,6,-6,-14,-10,14,66,154,286,470]
private theorem branch20 : ryserTree partialTotals20 lastRows = -199187814821824590737222725100527104 := by
  decide +kernel

private def partialTotals21 : List ℤ := [29295,-1287,-297,33,63,9,-25,-15,15,25,-9,-63,-33,297,1287,3473]
private theorem branch21 : ryserTree partialTotals21 lastRows = 50607097608437137469599160659656192 := by
  decide +kernel

private def partialTotals22 : List ℤ := [30933,-923,-375,-87,29,45,17,-15,-27,-11,25,57,45,-67,-351,-895]
private theorem branch22 : ryserTree partialTotals22 lastRows = -85905685872006113575770775804740096 := by
  decide +kernel

private def partialTotals23 : List ℤ := [27930,-1924,-518,12,106,44,-22,-36,-6,28,26,-20,-54,76,650,2108]
private theorem branch23 : ryserTree partialTotals23 lastRows = 144781029532513875951528992507257344 := by
  decide +kernel

private def partialTotals24 : List ℤ := [32648,-90,-64,-42,-24,-10,0,6,8,6,0,-10,-24,-42,-64,-90]
private theorem branch24 : ryserTree partialTotals24 lastRows = -135934573707398386396589404516228608 := by
  decide +kernel

private def partialTotals25 : List ℤ := [29645,-1091,-207,57,53,-11,-39,-15,29,45,1,-87,-123,101,937,2913]
private theorem branch25 : ryserTree partialTotals25 lastRows = 76549154697571635971754980495752704 := by
  decide +kernel

private def partialTotals26 : List ℤ := [31283,-727,-285,-63,19,25,3,-15,-13,9,35,33,-45,-263,-701,-1455]
private theorem branch26 : ryserTree partialTotals26 lastRows = -6148676460954688364324776968454656 := by
  decide +kernel

private def partialTotals27 : List ℤ := [28280,-1728,-428,36,96,24,-36,-36,8,48,36,-44,-144,-120,300,1548]
private theorem branch27 : ryserTree partialTotals27 lastRows = 227084130106283337380442155051819520 := by
  decide +kernel

private def partialTotals28 : List ℤ := [32193,-363,-207,-99,-31,5,17,13,1,-11,-15,-3,33,101,209,365]
private theorem branch28 : ryserTree partialTotals28 lastRows = -208064629611180039576772053176345088 := by
  decide +kernel

private def partialTotals29 : List ℤ := [29190,-1364,-350,0,46,4,-22,-8,22,28,-14,-80,-66,244,1210,3368]
private theorem branch29 : ryserTree partialTotals29 lastRows = 38498937199927661195931707676738048 := by
  decide +kernel

private def partialTotals30 : List ℤ := [30828,-1000,-428,-120,12,40,20,-8,-20,-8,20,40,12,-120,-428,-1000]
private theorem branch30 : ryserTree partialTotals30 lastRows = -78449790847104271728180776808218112 := by
  decide +kernel

private def partialTotals31 : List ℤ := [27825,-2001,-571,-21,89,39,-19,-29,1,31,21,-37,-87,23,573,2003]
private theorem branch31 : ryserTree partialTotals31 lastRows = 132080242887844602924304357878111744 := by
  decide +kernel

private def partialTotals32 : List ℤ := [32767,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
private theorem branch32 : ryserTree partialTotals32 lastRows = -176033359799663928450482047246164480 := by
  decide +kernel

private def partialTotals33 : List ℤ := [29764,-1002,-144,98,76,-2,-40,-22,20,38,0,-78,-100,142,1000,3002]
private theorem branch33 : ryserTree partialTotals33 lastRows = 64901004086802748057630103303619072 := by
  decide +kernel

private def partialTotals34 : List ℤ := [31402,-638,-222,-22,42,34,2,-22,-22,2,34,42,-22,-222,-638,-1366]
private theorem branch34 : ryserTree partialTotals34 lastRows = -17919362649485458103183210104831488 := by
  decide +kernel

private def partialTotals35 : List ℤ := [28399,-1639,-365,77,119,33,-37,-43,-1,41,35,-35,-121,-79,363,1637]
private theorem branch35 : ryserTree partialTotals35 lastRows = 229150446835492195547213688137129472 := by
  decide +kernel

private def partialTotals36 : List ℤ := [32312,-274,-144,-58,-8,14,16,6,-8,-18,-16,6,56,142,272,454]
private theorem branch36 : ryserTree partialTotals36 lastRows = -215302206131592495412029791708732928 := by
  decide +kernel

private def partialTotals37 : List ℤ := [29309,-1275,-287,41,69,13,-23,-15,13,21,-15,-71,-43,285,1273,3457]
private theorem branch37 : ryserTree partialTotals37 lastRows = 42012485371537140765336338174836224 := by
  decide +kernel

private def partialTotals38 : List ℤ := [30947,-911,-365,-79,35,49,19,-15,-29,-15,19,49,35,-79,-365,-911]
private theorem branch38 : ryserTree partialTotals38 lastRows = -92024794871752926109168113168253440 := by
  decide +kernel

private def partialTotals39 : List ℤ := [27944,-1912,-508,20,112,48,-20,-36,-8,24,20,-28,-64,64,636,2092]
private theorem branch39 : ryserTree partialTotals39 lastRows = 126019227833679416217113757568492032 := by
  decide +kernel

private def partialTotals40 : List ℤ := [32662,-78,-54,-34,-18,-6,2,6,6,2,-6,-18,-34,-54,-78,-106]
private theorem branch40 : ryserTree partialTotals40 lastRows = -166987209314621202474606760165547520 := by
  decide +kernel

private def partialTotals41 : List ℤ := [29659,-1079,-197,65,59,-7,-37,-15,27,41,-5,-95,-133,89,923,2897]
private theorem branch41 : ryserTree partialTotals41 lastRows = 65993755990573696271899700086930944 := by
  decide +kernel

private def partialTotals42 : List ℤ := [31297,-715,-275,-55,25,29,5,-15,-15,5,29,25,-55,-275,-715,-1471]
private theorem branch42 : ryserTree partialTotals42 lastRows = -8511473964787667253090086835405312 := by
  decide +kernel

private def partialTotals43 : List ℤ := [28294,-1716,-418,44,102,28,-34,-36,6,44,30,-52,-154,-132,286,1532]
private theorem branch43 : ryserTree partialTotals43 lastRows = 213941105788839906419829286385066496 := by
  decide +kernel

private def partialTotals44 : List ℤ := [32207,-351,-197,-91,-25,9,19,13,-1,-15,-21,-11,23,89,195,349]
private theorem branch44 : ryserTree partialTotals44 lastRows = -215766613984402405898950570727416320 := by
  decide +kernel

private def partialTotals45 : List ℤ := [29204,-1352,-340,8,52,8,-20,-8,20,24,-20,-88,-76,232,1196,3352]
private theorem branch45 : ryserTree partialTotals45 lastRows = 26079648951865470030533772853215744 := by
  decide +kernel

private def partialTotals46 : List ℤ := [30842,-988,-418,-112,18,44,22,-8,-22,-12,14,32,2,-132,-442,-1016]
private theorem branch46 : ryserTree partialTotals46 lastRows = -77627444927206278299152692031274496 := by
  decide +kernel

private def partialTotals47 : List ℤ := [27839,-1989,-561,-13,95,43,-17,-29,-1,27,15,-45,-97,11,559,1987]
private theorem branch47 : ryserTree partialTotals47 lastRows = 115522708952728814158648475139104256 := by
  decide +kernel

private def partialTotals48 : List ℤ := [32752,-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14]
private theorem branch48 : ryserTree partialTotals48 lastRows = -150356022179999141098183115695455744 := by
  decide +kernel

private def partialTotals49 : List ℤ := [29749,-1015,-155,89,69,-7,-43,-23,21,41,5,-71,-91,153,1013,3017]
private theorem branch49 : ryserTree partialTotals49 lastRows = 78667752491744581699864231500406272 := by
  decide +kernel

private def partialTotals50 : List ℤ := [31387,-651,-233,-31,35,29,-1,-23,-21,5,39,49,-13,-211,-625,-1351]
private theorem branch50 : ryserTree partialTotals50 lastRows = -9940143643355065381344652056617472 := by
  decide +kernel

private def partialTotals51 : List ℤ := [28384,-1652,-376,68,112,28,-40,-44,0,44,40,-28,-112,-68,376,1652]
private theorem branch51 : ryserTree partialTotals51 lastRows = 234259090902814096291611889168384512 := by
  decide +kernel

private def partialTotals52 : List ℤ := [32297,-287,-155,-67,-15,9,13,5,-7,-15,-11,13,65,153,285,469]
private theorem branch52 : ryserTree partialTotals52 lastRows = -197885936002572744584736957227598336 := by
  decide +kernel

private def partialTotals53 : List ℤ := [29294,-1288,-298,32,62,8,-26,-16,14,24,-10,-64,-34,296,1286,3472]
private theorem branch53 : ryserTree partialTotals53 lastRows = 60263038579642903003859569787822592 := by
  decide +kernel

private def partialTotals54 : List ℤ := [30932,-924,-376,-88,28,44,16,-16,-28,-12,24,56,44,-68,-352,-896]
private theorem branch54 : ryserTree partialTotals54 lastRows = -76032715004447918443310843398528512 := by
  decide +kernel

private def partialTotals55 : List ℤ := [27929,-1925,-519,11,105,43,-23,-37,-7,27,25,-21,-55,75,649,2107]
private theorem branch55 : ryserTree partialTotals55 lastRows = 145662469162869870644062140950724096 := by
  decide +kernel

private def partialTotals56 : List ℤ := [32647,-91,-65,-43,-25,-11,-1,5,7,5,-1,-11,-25,-43,-65,-91]
private theorem branch56 : ryserTree partialTotals56 lastRows = -138065656420207434775755316747928064 := by
  decide +kernel

private def partialTotals57 : List ℤ := [29644,-1092,-208,56,52,-12,-40,-16,28,44,0,-88,-124,100,936,2912]
private theorem branch57 : ryserTree partialTotals57 lastRows = 87284137783193701999479375253971456 := by
  decide +kernel

private def partialTotals58 : List ℤ := [31282,-728,-286,-64,18,24,2,-16,-14,8,34,32,-46,-264,-702,-1456]
private theorem branch58 : ryserTree partialTotals58 lastRows = 986843375309664175188565363597824 := by
  decide +kernel

private def partialTotals59 : List ℤ := [28279,-1729,-429,35,95,23,-37,-37,7,47,35,-45,-145,-121,299,1547]
private theorem branch59 : ryserTree partialTotals59 lastRows = 229483579220402503648152771077094912 := by
  decide +kernel

private def partialTotals60 : List ℤ := [32192,-364,-208,-100,-32,4,16,12,0,-12,-16,-4,32,100,208,364]
private theorem branch60 : ryserTree partialTotals60 lastRows = -204784661156828838199224665973947904 := by
  decide +kernel

private def partialTotals61 : List ℤ := [29189,-1365,-351,-1,45,3,-23,-9,21,27,-15,-81,-67,243,1209,3367]
private theorem branch61 : ryserTree partialTotals61 lastRows = 44947610414754042043872100679327232 := by
  decide +kernel

private def partialTotals62 : List ℤ := [30827,-1001,-429,-121,11,39,19,-9,-21,-9,19,39,11,-121,-429,-1001]
private theorem branch62 : ryserTree partialTotals62 lastRows = -65255667672400631855825092286194176 := by
  decide +kernel

private def partialTotals63 : List ℤ := [27824,-2002,-572,-22,88,38,-20,-30,0,30,20,-38,-88,22,572,2002]
private theorem branch63 : ryserTree partialTotals63 lastRows = 133782262185059017418570790823739904 := by
  decide +kernel

private def states : List (ℤ × List ℤ) := [
  (1, partialTotals0),
  (-1, partialTotals1),
  (-1, partialTotals2),
  (1, partialTotals3),
  (-1, partialTotals4),
  (1, partialTotals5),
  (1, partialTotals6),
  (-1, partialTotals7),
  (-1, partialTotals8),
  (1, partialTotals9),
  (1, partialTotals10),
  (-1, partialTotals11),
  (1, partialTotals12),
  (-1, partialTotals13),
  (-1, partialTotals14),
  (1, partialTotals15),
  (-1, partialTotals16),
  (1, partialTotals17),
  (1, partialTotals18),
  (-1, partialTotals19),
  (1, partialTotals20),
  (-1, partialTotals21),
  (-1, partialTotals22),
  (1, partialTotals23),
  (1, partialTotals24),
  (-1, partialTotals25),
  (-1, partialTotals26),
  (1, partialTotals27),
  (-1, partialTotals28),
  (1, partialTotals29),
  (1, partialTotals30),
  (-1, partialTotals31),
  (-1, partialTotals32),
  (1, partialTotals33),
  (1, partialTotals34),
  (-1, partialTotals35),
  (1, partialTotals36),
  (-1, partialTotals37),
  (-1, partialTotals38),
  (1, partialTotals39),
  (1, partialTotals40),
  (-1, partialTotals41),
  (-1, partialTotals42),
  (1, partialTotals43),
  (-1, partialTotals44),
  (1, partialTotals45),
  (1, partialTotals46),
  (-1, partialTotals47),
  (1, partialTotals48),
  (-1, partialTotals49),
  (-1, partialTotals50),
  (1, partialTotals51),
  (-1, partialTotals52),
  (1, partialTotals53),
  (1, partialTotals54),
  (-1, partialTotals55),
  (-1, partialTotals56),
  (1, partialTotals57),
  (1, partialTotals58),
  (-1, partialTotals59),
  (1, partialTotals60),
  (-1, partialTotals61),
  (-1, partialTotals62),
  (1, partialTotals63)
]

private theorem verifiedStates : ryserPrefixTotals totals firstRows = states := by
  decide +kernel

theorem spezia_permanent16 : (speziaMatrix 16).permanent = 279549743774208227086317226131456 := by
  rw [← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals, ryserTree_split, verifiedStates, states,
    List.map_cons, List.map_nil,
    branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21, branch22, branch23, branch24, branch25, branch26, branch27, branch28, branch29, branch30, branch31, branch32, branch33, branch34, branch35, branch36, branch37, branch38, branch39, branch40, branch41, branch42, branch43, branch44, branch45, branch46, branch47, branch48, branch49, branch50, branch51, branch52, branch53, branch54, branch55, branch56, branch57, branch58, branch59, branch60, branch61, branch62, branch63]
  decide +kernel
