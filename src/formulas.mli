open Nat

module Symbols : sig
  type 'n funsym 
  type 'n relsym
  type 'n sym =
      | Funsym : 'n funsym -> 'n sym
      | Relsym : 'n relsym -> 'n sym
  val create_funsym : string -> 'n nat_s -> ('n nat_s) funsym
  val create_relsym : string -> 'n nat_s -> ('n nat_s) relsym
  val funsym_arity : ('n nat_s) funsym -> int
  val relsym_arity : ('n nat_s) relsym -> int
  val string_of_relsym : ('n nat_s) relsym -> string
  val string_of_funsym : ('n nat_s) funsym -> string
end

module type Language = sig
    open Symbols
    (*DEBUG ONLY TODO: DELETE*)
    val funsym_list : (string * nat) list
    val relsym_list : (string * nat) list

    val funsym : string -> 'n nat_s -> ('n nat_s) funsym option
    val relsym : string -> 'n nat_s -> ('n nat_s) relsym option
end

module type LanguageScheme = sig
    val funsym : (string * int) list
    val relsym : (string * int) list
end

module MakeLanguage(_ : LanguageScheme) : Language


module Formulas (_ : Language) : sig
    open Symbols
    type _ term =
    | Var : 'm vartype -> 'm vartype term
    | Fun : ('n nat_s) funsym * ('m vartype term, ('n nat_s)) natlist -> 'm vartype term
    type _ formula =
    | Top | Bot
    | And    : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Or     : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Imp    : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Forall : string * ('m s) vartype formula -> 'm vartype formula
    | Exists : string * ('m s) vartype formula -> 'm vartype formula
    | Rel    : ('n nat_s) relsym * ('m vartype term, ('n nat_s)) natlist -> 'm vartype formula

    type cformula = zero vartype formula
    
    val subst : ('m vartype -> 'm vartype term) -> 'm vartype formula -> 'm vartype formula
    val subst_term : ('m vartype -> 'm vartype term) -> 'm vartype term -> 'm vartype term 
    val extenv : ('m vartype -> 'm vartype term) -> ('m s vartype -> 'm s vartype term) 
    val up_term : 'm vartype term -> 'm s vartype term
    val subst_down : ('m s vartype -> 'm vartype term) -> 'm s vartype formula -> 'm vartype formula 
    val subst_first_and_down : 'm vartype term -> 'm s vartype formula -> 'm vartype formula
    val subst_first  : 'm vartype term -> 'm vartype formula -> 'm vartype formula

    val subst_up : ('m vartype -> 'm s vartype term) -> 'm vartype formula -> 'm s vartype formula
    val up_formula : 'm vartype formula -> 'm s vartype formula
    val down_formula : 'm s vartype formula -> 'm vartype formula
    val alpha_equiv : 'm vartype formula -> 'm vartype formula -> bool

    type 'm print_env = 'm -> string

    val string_of_term :    'm print_env -> 'm term -> string
    val string_of_formula : 'm vartype print_env -> 'm vartype formula -> string
    val string_of_formula_raw : 'm vartype formula -> string
    val string_of_term_raw : 'm vartype term -> string
    val string_of_cformula : cformula -> string
    val pp_print_formula  :  Format.formatter -> 'm vartype print_env -> 'm vartype formula -> unit
    val pp_print_cformula  :  Format.formatter -> cformula -> unit
end
