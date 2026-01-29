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
    | Var : 'm -> 'm term
    | Fun : ('n nat_s) funsym * ('m term, ('n nat_s)) natlist -> 'm term
    type _ formula =
    | Top | Bot
    | And    : 'm formula * 'm formula -> 'm formula
    | Or     : 'm formula * 'm formula -> 'm formula
    | Imp    : 'm formula * 'm formula -> 'm formula
    | Forall : string * ('m s) formula -> 'm formula
    | Exists : string * ('m s) formula -> 'm formula
    | Rel    : ('n nat_s) relsym * ('m term, ('n nat_s)) natlist -> 'm formula

    type cformula = zero formula
    
    val subst : ('m s -> 'm s term) -> 'm s formula -> 'm s formula
    val subst_term : ('m s -> 'm s term) -> 'm s term -> 'm s term 
    val extenv : ('m -> 'm term) -> ('m s -> 'm s term) 
    val up_term : 'm s term -> 'm s s term
    val subst_down : ('m s s -> 'm s term) -> 'm s s formula -> 'm s formula 
    val subst_first_and_down : 'm s term -> 'm s s formula -> 'm s formula

    val up_formula : 'm s formula -> 'm s s formula

    val natlist_to_list : ('a, 'n) natlist -> 'a list
    val string_of_term : 'm term -> string
    val string_of_formula : 'a formula -> string
    val pp_print_formula  : Format.formatter -> 'a formula -> unit
end
