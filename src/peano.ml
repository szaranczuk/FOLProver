open Formulas
open Logic

module PeanoScheme : LanguageScheme = struct
  let funsym = [("+", 2); ("⋅", 2); ("0", 0); ("1", 0); ("S", 1)]
  let relsym = [("≤", 2); ("=", 2)]
end

module Peano = struct
    module L = MakeLanguage(PeanoScheme)
    module F  = Formulas(L)
    open Theorem(L)(F)
    open Parse_formulas.Make(L)(F)
    type axiom = 
      | ZeroNotSucc of string         (* 0 ≠ S x*)
      | EqIfSuccEq of string * string    (*S x = S y → x = y*)
      | Induction of string (*( φ(0) ∧ ∀x. ( φ(x) → φ(S x) )) → ∀x. φ(x)*)
      | ZeroAdd of string (* 0 + x = x *)
      | SuccAdd of string * string  (* (S x) + y = S (x + y) *)
      | ZeroMul of string (* 0 ⋅ x = 0*)
      | SuccMul of string * string (* (S x) ⋅ y = x ⋅ y + y*)
      | EqRefl of string (* x = x *)
      | EqSymm of string * string (* x = y → y = x *)
      | EqTrans of string * string * string (* x = y ∧ y = z → x = z *)
      | OneIsSuccZero
      | SuccEqIfEq of string * string
      | AddEqIfLeftEq of string * string
      | AddEqIfRightEq of string * string
  
    let axiom env ax =
      match ax with
      | ZeroNotSucc x -> parse_formula_env_exn env (Printf.sprintf "=(0, S(%s)) -> ⊥" x)
      | EqIfSuccEq (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(S(%s), S(%s)) -> =(%s, %s)" x y x y)
      | Induction phi -> 
        begin match parse_formula_env_exn env phi with
        | Forall(x, phi) -> 
          let phi0 = F.subst_first_and_down (parse_term_env_exn env "0") phi in
          let phisx = F.subst_first (parse_term_env_exn (add_variable env x) (Printf.sprintf "S(%s)" x)) phi in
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
      | SuccEqIfEq (x, y) -> parse_formula_env_exn env (Printf.sprintf "=(%s, %s) -> =(S(%s), S(%s))" x y x y)
      | AddEqIfLeftEq (x, y) -> parse_formula_env_exn env (Printf.sprintf "∀z. =(%s, %s) -> =(+(%s, z), +(%s, z))" x y x y)
      | AddEqIfRightEq (x, y) -> parse_formula_env_exn env (Printf.sprintf "∀z. =(%s, %s) -> =(+(z, %s), +(z, %s))" x y x y)
    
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
    let succ_eq_if_eq x y = SuccEqIfEq(x, y)
    let add_eq_if_left_eq x y = AddEqIfLeftEq(x, y)
    let add_eq_if_right_eq x y = AddEqIfRightEq(x, y)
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
  
let add_zero_right_pf = proof [] [] "∀x. =(+(x, 0), x)" 
  |> have_axiom (Peano.induction "∀x. =(+(x, 0), x)") "ind"
  |> apply_assm "ind"
  |> split
  |> have_axiom (Peano.zero_add "0") "zero_add"
  |> exact_assm "zero_add"
  |> intro "x"
  |> intro "step"
  |> apply "=(+(S(x), 0), S(+(x, 0))) → =(+(S(x), 0), S(x))"
  |> intro "h1"
  |> have_axiom (Peano.succ_eq_if_eq "+(x, 0)" "x") "h2"
  |> have_axiom (Peano.eq_trans "+(S(x), 0)" "S(+(x, 0))" "S(x)") "h3"
  |> apply_assm "h3"
  |> split
  |> exact_assm "h1"
  |> apply_assm "h2"
  |> exact_assm "step"
  |> have_axiom (Peano.succ_add "x" "0") "h1"
  |> exact_assm "h1"

let add_zero_right_loc = ("∀x. =(+(x, 0), x)", add_zero_right_pf)

let add_zero_comm_pf = proof [] [] "∀x. =(+(x, 0), +(0, x))"
  |> intro "x"
  |> have_axiom (Peano.eq_trans "+(x, 0)" "x" "+(0, x)") "h1"
  |> apply_assm "h1"
  |> split
  |> apply "(∀z. =(+(z, 0), z)) → =(+(x, 0), x)"
  |> intro "h2"
  |> specialize_at_assm "h2" "h2'" "x"
  |> exact_assm "h2'"
  |> apply_thm add_zero_right_loc
  |> have_axiom (Peano.zero_add "x") "zadd"
  |> have_axiom (Peano.eq_symm "+(0, x)" "x") "h3"
  |> apply_assm "h3"
  |> apply_assm "zadd"

let add_zero_comm_loc = ("∀x. =(+(x, 0), +(0, x))", add_zero_comm_pf)

let succ_add_right_pf = proof [] [] "∀x.∀y. =(+(y, S(x)), S(+(y, x)))"
  |> intro "x"
  |> have_axiom (Peano.induction "∀y. =(+(y, S(x)), S(+(y, x)))") "ind"
  |> apply_assm "ind"
  |> split
  |> have_axiom (Peano.eq_trans "+(0, S(x))" "+(S(x), 0)" "S(+(0, x))") "ax"
  |> apply_assm "ax"
  |> split
  |> apply ( "(" ^ (fst add_zero_comm_loc) ^ ") → " ^ "=(+(0, S(x)), +(S(x), 0))")
  |> intro "hh"
  |> specialize_at_assm "hh" "hh'" "S(x)"
  |> have_axiom (Peano.eq_symm "+(S(x), 0)" "+(0, S(x))") "hhh"
  |> apply_assm "hhh"
  |> exact_assm "hh'"
  |> apply_thm add_zero_comm_loc
  |> have_axiom (Peano.eq_trans "+(S(x), 0)" "S(+(x, 0))" "S(+(0, x))") "ax2"
  |> apply_assm "ax2"
  |> split
  |> have_axiom (Peano.succ_add "x" "0") "hh"
  |> exact_assm "hh"
  |> have_axiom (Peano.succ_eq_if_eq "+(x, 0)" "+(0, x)") "hh"
  |> apply_assm "hh"
  |> apply ( "(" ^ (fst add_zero_comm_loc) ^ ") → " ^ "=(+(x, 0), +(0, x))")
  |> intro "hhh"
  |> specialize_at_assm "hhh" "hhh'" "x"
  |> exact_assm "hhh'"
  |> apply_thm add_zero_comm_loc
  |> intro "y"
  |> intro "step"
  |> have_axiom (Peano.eq_trans "+(S(y), S(x))" "S(+(y, S(x)))" "S(+(S(y), x))") "h"
  |> apply_assm "h"
  |> split
  |> have_axiom (Peano.succ_add "y" "S(x)") "hh"
  |> apply_assm "hh"
  |> have_axiom (Peano.eq_trans "S(+(y, S(x)))" "S(S(+(y, x)))" "S(+(S(y), x))") "hh"
  |> apply_assm "hh"
  |> split
  |> have_axiom (Peano.succ_eq_if_eq "+(y, S(x))" "S(+(y, x))") "hhh"
  |> apply_assm "hhh"
  |> exact_assm "step"
  |> have_axiom (Peano.eq_symm "S(+(S(y), x))" "S(S(+(y, x)))") "sym"
  |> apply_assm "sym"
  |> have_axiom (Peano.succ_eq_if_eq "+(S(y), x)" "S(+(y, x))") "hhh"
  |> apply_assm "hhh"
  |> have_axiom (Peano.succ_add "y" "x") "hhhh"
  |> exact_assm "hhhh"

  
let succ_add_right_loc = ("∀x.∀y. =(+(y, S(x)), S(+(y, x)))", succ_add_right_pf)

let add_comm_pf = proof [] [] "∀x.∀y. =(+(x, y), +(y, x))" 
  |> intro "x"
  |> have_axiom (Peano.induction "∀y. =(+(x, y), +(y, x))") "ind"
  |> apply_assm "ind"
  |> split
  |> apply "(∀z. =(+(z, 0), +(0, z))) → =(+(x, 0), +(0, x))"
  |> intro "h1"
  |> specialize_at_assm "h1" "h1'" "x"
  |> exact_assm "h1'"
  |> apply_thm add_zero_comm_loc
  |> intro "y"
  |> intro "step"
  |> have_axiom (Peano.eq_trans "+(x, S(y))" "S(+(x, y))" "+(S(y), x)") "ax"
  |> apply_assm "ax"
  |> split
  |> apply "(∀x. ∀y. =(+(y, S(x)), S(+(y, x)))) → =(+(x, S(y)), S(+(x, y)))"
  |> intro "h"
  |> specialize_at_assm "h" "h'" "y"
  |> specialize_at_assm "h'" "h''" "x"
  |> exact_assm "h''"
  |> apply_thm succ_add_right_loc
  |> have_axiom (Peano.eq_symm "+(S(y), x)" "S(+(x, y))") "sym"
  |> apply_assm "sym"
  |> have_axiom (Peano.eq_trans "+(S(y), x)" "S(+(y, x))" "S(+(x, y))") "h"
  |> apply_assm "h"
  |> split
  |> have_axiom (Peano.succ_add "y" "x") "hh"
  |> exact_assm "hh"
  |> have_axiom (Peano.succ_eq_if_eq "+(y, x)" "+(x, y)") "hh"
  |> apply_assm "hh"
  |> have_axiom (Peano.eq_symm "+(x, y)" "+(y, x)") "sym2"
  |> apply_assm "sym2"
  |> exact_assm "step"