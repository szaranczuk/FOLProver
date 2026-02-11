open Formulas
open Logic

module PeanoScheme : LanguageScheme = struct
  let funsym = [("+", 2); ("⋅", 2); ("0", 0); ("1", 0); ("S", 1)]
  let relsym = [("≤", 2); ("=", 2)]
end

module Peano = struct
    [@@@warning "-32-37"]
    module L = MakeLanguage(PeanoScheme)
    module F  = Formulas(L)
    open Theorem(L)(F)
    open Parse_formulas.Make(L)(F)
    type axiom = 
      | ZeroNotSucc of string         (* 0 ≠ S x*)
      | EqIfSuccEq of string * string    (*S x = S y → x = y*)
      | Induction of string (*( φ(0) ∧ ∀x. ( φ(x) → φ(S x) )) → ∀x. φ(x)*)
      | ZeroAdd of string (* 0 + x = 0 *)
      | SuccAdd of string * string  (* (S x) + y = S (x + y) *)
      | ZeroMul of string (* 0 ⋅ x = 0*)
      | SuccMul of string * string (* (S x) ⋅ y = x ⋅ y + y*)
      | EqRefl of string (* x = x *)
      | EqSymm of string * string (* x = y → y = x *)
      | EqTrans of string * string * string (* x = y ∧ y = z → x = z *)
      | OneIsSuccZero
  
    let axiom env ax =
      match ax with
      | ZeroNotSucc x -> parse_formula_env_exn env (Printf.sprintf "=(0, S(%s)) -> ⊥" x)
      | EqIfSuccEq (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(S(%s), S(%s)) -> =(%s, %s)" x y x y)
      | Induction phi -> 
        begin match parse_formula_env_exn env phi with
        | Forall(x, phi) -> 
          let phi0 = F.subst_first_and_down (parse_term_env_exn env "0") phi in
          let phisx = F.subst_first (parse_term_env_exn (up_env env) (Printf.sprintf "S(%s)" x)) phi in
          let step = F.Forall(x, Imp(phi, phisx))
          in Imp(And(phi0, step), Forall(x, phi))
        | _ -> failwith "induction: formula is not universal"
        end
      | ZeroAdd x -> parse_formula_env_exn env (Printf.sprintf "=(+(0, %s), %s)" x x)
      | SuccAdd (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(+(S(%s), %s), S(+(%s, %s)))" x y x y)
      | ZeroMul x -> parse_formula_env_exn env (Printf.sprintf "=(⋅(0, %s), 0)" x)
      | SuccMul (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(⋅(S(%s), %s), +(⋅(%s, %s), %s))" x y x y y)
      | EqRefl x -> parse_formula_env_exn env (Printf.sprintf "=(%s, %s)" x x)
      | EqSymm (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(%s, %s) -> =(%s, %s)" x y y x)
      | EqTrans (x, y, z) -> parse_formula_env_exn env (Printf.sprintf "=(%s, %s) ∧ =(%s, %s) -> =(%s, %s)" x y y z x z)
      | OneIsSuccZero -> parse_formula_env_exn env ("=(1, S(0))")
    
    let zero_not_succ x = ZeroNotSucc x
    let eq_if_succ_eq x y = EqIfSuccEq (x, y)
    let induction phi = Induction phi
    let zero_add x = ZeroAdd x
    let succ_add x y = SuccAdd (x, y)
    let zero_mul x = ZeroMul x
    let succ_mul x y = SuccMul(x, y)
    let eq_refl x = EqRefl x
    let eq_symm x y = EqSymm (x, y)
    let eq_trans x y z = EqTrans (x, y, z)
    let one_is_succ_zero = OneIsSuccZero
end




module ProverAPI = Proverapi.ProverAPI(Peano)
open ProverAPI

let as1 = "=(y, ⋅(x, 1))"
let col = "=(y, x)"

let pf = proof ["x"; "y"] [("h1", as1)] col

let pf2 = proof [] [("h1", "∀x. =(0, x)")] "⊥"
  |> specialize_at_assm "h1" "h2" "1"
  |> have_axiom (Peano.one_is_succ_zero) "h3"
  |> have_axiom (Peano.eq_trans "0" "1" "S(0)") "h4"
  |> apply "=(0, S(0)) -> ⊥"
  |> have_axiom (Peano.zero_not_succ "0") "zero_not_succ"
  |> exact_assm "zero_not_succ"
  |> apply_assm "h4"
  |> split
  |> exact_assm "h2"
  |> exact_assm "h3"
let pf3 = proof [] [] "∀x. ∃y. =(x, y)"
  |> intro "x"
  |> use "x"
  |> have_axiom (Peano.eq_refl "x") "h1"
  |> exact_assm "h1"

let pf4 = proof ["x"] [
  "h1", "≤(0,0)"; 
  "h2", "≤(0, 1)"; 
  "h3", "=(x, 0) ∨ =(x, 1)"; 
  "h4", "∀y. =(x, y) ∧ ≤(0, y) -> ≤(0, x)"]  
  "≤(0, x)"
  |> cases "h3" "zero" "one"
  |> apply "((=(x, 0) ∧ ≤(0, 0)) → ≤(0, x))"
  |> specialize_assm "h4" "0"
  |> split
  |> exact_assm "zero"
  |> exact_assm "h1"
  |> apply "((=(x, 1) ∧ ≤(0, 1)) → ≤(0, x))"
  |> specialize_assm "h4" "1"
  |> split
  |> exact_assm "one"
  |> exact_assm "h2"
  
let pf5 = proof ["x"] ["h1", "∃y. =(x, S(y))"] "=(x, 0) → ⊥"
  |> have "h1" "x_is_succ"
  |> have_axiom (Peano.zero_not_succ "y") "zero_not_y_succ"
  |> intro "x_eq_zero"
  |> apply_assm "zero_not_y_succ"
  |> have_axiom (Peano.eq_trans "0" "x" "S(y)") "h2"
  |> apply_assm "h2"
  |> split
  |> have_axiom (Peano.eq_symm "x" "0") "h3"
  |> exact_assm "h3"
  |> exact_assm "x_eq_zero"
  |> exact_assm "x_is_succ"