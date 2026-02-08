open Nat 
open Formulas
open Logic
open Prover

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

module Log = Logic(Peano)
module PfZip = ProofZipper(Peano)
module MyProv = ProverKernel(Peano);;
module Parser = Parse_formulas.Make(Peano.L)(Peano.F)


open Peano
open L
open Log
open F
open Parser

let _ = Printf.printf "%d\n" (Nat.int_of_nat (Nat (NS (NS Z))))

let f1 : cformula = Exists ("x", Forall("y", Rel(relsym "≤" (NS (NS Z)) |> Option.get, Cons(Var Z, Cons (Var (S Z), Nil)))))

let f2 : cformula = Imp(Rel (relsym "=" (NS (NS Z)) |> Option.get, Cons (Fun (funsym "0" Z |> Option.get, Nil), Cons (Fun (funsym "1" Z |> Option.get, Nil), Nil))), Top)

let f3 : cformula = 
  match parse_formula "∃x.∀y. ≤(x, y)" with 
  | Ok phi -> phi
  | Error str -> failwith str
let th = Log.debug_create_theorem [("h1", f2); ("h2", f1)] [] f1

let pfzip = PfZip.Z (Root, new_proof (debug_create_env [("h1" ,f1)] []) f1)