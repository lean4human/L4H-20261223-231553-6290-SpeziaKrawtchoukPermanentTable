import Reflected21Data

open Reflected21

private theorem block336 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,false,false,false] = 2159580720648347425395056368970955065081337531650779982121270794790832818880512 :=
  by decide +kernel

private theorem block337 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,false,false,true] = -2174866694264129771316675814901625770491221960608169513419270872151440672948224 :=
  by decide +kernel

private theorem block338 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,false,true,false] = -2099665805309809639023461004907194389215775787675198010980086103550308825169920 :=
  by decide +kernel

private theorem block339 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,false,true,true] = 2114940998605988457216493909542968521725708671185626655090821704425331805388800 :=
  by decide +kernel

private theorem block340 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,true,false,false] = -2262577479536465478072711805050297259061821298887101301153088443451142014238720 :=
  by decide +kernel

private theorem block341 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,true,false,true] = 2277873976510817683239291398840581446013558350285753402161114425752256732200960 :=
  by decide +kernel

private theorem block342 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,true,true,false] = 2202459631399563490082920056361804734465120222015376934398319829329384545714176 :=
  by decide +kernel

private theorem block343 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,false,true,true,true] = -2217745236478852896823367865286936503792047491845827473071528536312578370961408 :=
  by decide +kernel

private theorem block344 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,false,false,false] = -2008575754396964978217565935842367560674631932710918101584505343402258915655680 :=
  by decide +kernel

private theorem block345 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,false,false,true] = 2023971531484008394086015112911870441569002670905403324265580451090708771635200 :=
  by decide +kernel

private theorem block346 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,false,true,false] = 1948580183464583248180199069690769923556801382319671305636843652130448384983040 :=
  by decide +kernel

private theorem block347 :
    evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd [true,false,true,false,true,true,false,true,true] = -1963965090756984818801586096320399415814869191458285182845131326349715278135296 :=
  by decide +kernel

theorem Reflected21.blockSum1Part28 :
    (flags28.map (evaluateReflectedBlock prefixPairs suffixPairs totalsEven1 totalsOdd)).sum =
      10981370101115944607394010129233361161165177112020620340232301518981693440 := by
  simp only [flags28, List.map_cons, List.map_nil,
    block336, block337, block338, block339, block340, block341, block342, block343, block344, block345, block346, block347]
  decide +kernel
