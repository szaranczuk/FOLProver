open Nat

module Symbols : sig
  type 'n funsym 
  type 'n relsym
  type 'n sym =
      | Funsym : 'n funsym -> 'n sym
      | Relsym : 'n relsym -> 'n sym
  val create_funsym : string -> 'n s -> ('n s) funsym
  val create_relsym : string -> 'n s -> ('n s) relsym
  val funsym_arity : ('n s) funsym -> int
  val relsym_arity : ('n s) relsym -> int
  val pp_funsym : ('n s) funsym -> string
  val pp_relsym : ('n s) relsym -> string
end

module type Language = sig
    open Symbols
    val funsym : string -> 'n s -> ('n s) funsym option
    val relsym : string -> 'n s -> ('n s) relsym option
end

module type LanguageScheme = sig
    val funsym : (string * int) list
    val relsym : (string * int) list
end

module MakeLanguage(S : LanguageScheme) : Language


module Formulas (L : Language) : sig
    open Symbols
    type _ term =
    | Var : 'm -> 'm term
    | Fun : ('n s) funsym * ('m term, ('n s)) natlist -> 'm term
    type _ formula =
    | Top | Bot
    | And    : 'm formula * 'm formula -> 'm formula
    | Or     : 'm formula * 'm formula -> 'm formula
    | Imp    : 'm formula * 'm formula -> 'm formula
    | Forall : string * ('m s) formula -> 'm formula
    | Exists : string * ('m s) formula -> 'm formula
    | Rel    : ('n s) relsym * ('m term, ('n s)) natlist -> 'm formula

    type cformula = zero formula
    
    val subst : ('m s -> 'm s term) -> 'm s formula -> 'm s formula
    val subst_term : ('m s -> 'm s term) -> 'm s term -> 'm s term 
    val extenv : ('m -> 'm term) -> ('m s -> 'm s term) 
    val up_term : 'm s term -> 'm s s term

    val natlist_to_list : ('a, 'n) natlist -> 'a list
    val pp_term : 'm term -> string
    val pp_formula : 'a formula -> string
end