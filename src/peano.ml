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

let pf2 = proof [] [("h1", "∀x. =(x, 0)")] "=(1, 0)"
let pf3 = proof [] ["h1", "∀z. =(z,z)"] "∀x. ∃y. =(x, y)"
  |> intro "y"
  |> use "y"
  |> specialize "h1" "y"

let pf4 = proof ["x"] [
  "h1", "≤(0,0)"; 
  "h2", "≤(0, 1)"; 
  "h3", "=(x, 0) ∨ =(x, 1)"; 
  "h4", "∀y. =(x, y) ∧ ≤(0, y) -> ≤(0, x)"]  
  "≤(0, x)"
  |> cases "h3" "zero" "one"
  |> apply "((=(x, 0) ∧ ≤(0, 0)) → ≤(0, x))"
  |> specialize "h4" "0"
  |> split
  |> exact_assm "zero"
  |> exact_assm "h1"
  |> apply "((=(x, 1) ∧ ≤(0, 1)) → ≤(0, x))"
  |> specialize "h4" "1"
  |> split
  |> exact_assm "one"
  |> exact_assm "h2"