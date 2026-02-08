open Formulas
open Logic

module PeanoScheme : LanguageScheme = struct
  let funsym = [("+", 2); ("⋅", 2); ("0", 0); ("1", 0)]
  let relsym = [("≤", 2); ("=", 2)]
end

module Peano : Theory = struct
    module L = MakeLanguage(PeanoScheme)
    module F  = Formulas(L)
    type axiom = unit
    let axiom : axiom -> F.cformula = fun _ -> Top
end

module ProverAPI = Proverapi.ProverAPI(Peano)
open ProverAPI

let as1 = "=(y, ⋅(x, 1))"
let col = "=(y, x)"

let pf = proof ["x"; "y"] [("h1", as1)] col
