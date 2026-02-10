open Formulas
open Logic
open Nat

module Make (L : Language) (F : module type of Formulas(L)) : sig
  open Theorem(L)(F)
  val parse_formula : string -> (F.cformula, string) result
  val parse_formula_exn : string -> F.cformula
  val parse_untyped : string -> (Formula_ast.formula, string) result
  val parse_term : string -> (zero vartype F.term, string) result
  val parse_term_exn : string -> zero vartype F.term
  val parse_untyped_term : string -> (Formula_ast.term, string) result
  val parse_formula_env : 'm vartype env -> string -> ('m vartype F.formula, string) result
  val parse_formula_env_exn :  'm vartype env -> string -> 'm vartype F.formula
  val parse_term_env : 'm vartype env -> string -> ('m vartype F.term, string) result
  val parse_term_env_exn : 'm vartype env -> string -> 'm vartype F.term
end
