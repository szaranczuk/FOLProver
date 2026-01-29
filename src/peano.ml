open Nat 
open Formulas
open Logic

module PeanoScheme : LanguageScheme = struct
  let funsym = [("+", 2); ("⋅", 2); ("0", 0); ("1", 0)]
  let relsym = [("≤", 2); ("=", 2)]
end

module PeanoL = MakeLanguage(PeanoScheme)

module F = Formulas(PeanoL)

open PeanoL
open F

let _ = Printf.printf "%d\n" (Nat.int_of_nat (Nat (NS (NS Z))))

let f1 : F.cformula = Exists ("x", Forall("y", Rel(relsym "≤" (NS (NS Z)) |> Option.get, Cons(Var Z, Cons (Var (S Z), Nil)))))