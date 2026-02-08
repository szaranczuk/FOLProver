open Formulas

module Make (L : Language) (F : module type of Formulas(L)) : sig
  val parse_formula : string -> (F.cformula, string) result
  val parse_formula_exn : string -> F.cformula
  val parse_untyped : string -> (Formula_ast.formula, string) result
end
