import Reflected21Data

open Reflected21

private theorem block240 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,false,false,false] = 4696816293538526669935893746336394228160263347191317974397256552433351393280 :=
  by decide +kernel

private theorem block241 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,false,false,true] = -4535276759925400220617380583622196621183400382041576931426273952031913803776 :=
  by decide +kernel

private theorem block242 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,false,true,false] = -4644220730490019600383922266169985192060719421399013124152887582328147148800 :=
  by decide +kernel

private theorem block243 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,false,true,true] = 4482070483007222923805517013543184475234028130116392844647007465640244019200 :=
  by decide +kernel

private theorem block244 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,true,false,false] = -4434386156651832792705131456107228226067584355940731771743625383119895396352 :=
  by decide +kernel

private theorem block245 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,true,false,true] = 4272441393169387746533469837403088609630091681411038296237252317319935295488 :=
  by decide +kernel

private theorem block246 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,true,true,false] = 4380704080609647423996494700683429309780851047909236809005397358405216108544 :=
  by decide +kernel

private theorem block247 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,false,true,true,true] = -4218149647126010426288642568915650407378314568843519337575692971110060523520 :=
  by decide +kernel

private theorem block248 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,false,false,false] = -6098042082388583423535603215246985577909781111529447801423429293172043284480 :=
  by decide +kernel

private theorem block249 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,false,false,true] = 5932594091319980233385732017965139840152003047547159902407703132016627154944 :=
  by decide +kernel

private theorem block250 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,false,true,false] = 6037318353503282320535929286300574481331236261137151758903697528450109669376 :=
  by decide +kernel

private theorem block251 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [false,true,true,true,true,true,false,true,true] = -5871267614721623912217120740020771986279404327333839372138368538894768537600 :=
  by decide +kernel

theorem Reflected21.blockSum1Part20 :
    (flags20.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      601703844576942445235772148992933409269348224169247138036633608654946304 := by
  simp only [flags20, List.map_cons, List.map_nil,
    block240, block241, block242, block243, block244, block245, block246, block247, block248, block249, block250, block251]
  decide +kernel
