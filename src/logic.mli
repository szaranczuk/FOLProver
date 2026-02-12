open Nat
open Formulas

module Theorem (L : Language) (F : module type of Formulas(L)) : sig

    type 'm env 
    type env_any = Env : 'm vartype env -> env_any

    type 'm theorem 
    type theorem_any = Th : 'm vartype theorem -> theorem_any
    
    val empty_env : zero vartype env
    val add_assumption : 'm vartype env -> string -> 'm vartype F.formula -> 'm vartype env
    val add_variable   : 'm vartype env -> string -> 'm s vartype env
    val get_assumption : 'm vartype env -> string -> 'm vartype F.formula option
    val get_variable   : 'm vartype env -> string -> 'm vartype option
    val env_formulas_to_list : 'm vartype env -> (string * 'm vartype F.formula) list
    val env_variables_to_list : 'm vartype env -> (string * 'm vartype) list
    val up_env : 'm vartype env -> 'm s vartype env
    val is_in_fv_env : 'm vartype env -> string -> bool 
    val is_in_fv_formula : 'm vartype env -> 'm vartype F.formula -> string -> bool
    val move_variable_to_z_and_up : 'm vartype env -> 'm vartype F.formula -> string -> 'm s vartype env * 'm s vartype F.formula
    val move_variable_to_z : 'm vartype env -> 'm vartype F.formula -> string -> 'm vartype env * 'm vartype F.formula
    val th_assumptions : 'm vartype theorem -> 'm vartype env 
    val th_consequence : 'm vartype theorem -> 'm vartype F.formula 
    val up_theorem : string -> 'm vartype theorem -> 'm s vartype theorem
    val string_of_th_consequence : 'm vartype theorem -> string
    val print_env_of_env : 'm vartype env -> 'm vartype F.print_env 
    val pp_print_theorem : Format.formatter -> theorem_any -> unit

end

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    open Theorem(L)(F)
    type axiom
    val axiom : 'm vartype env -> axiom -> 'm vartype F.formula
end

module Logic (T : Theory) : sig
  
    open T
    open Theorem(T.L)(T.F)

    type 'm local_thms = (string * 'm theorem) list
    type 'm hole_env = 'm local_thms * 'm env
    val empty_hole_env : 'm vartype hole_env
    val variable_env_of_hole_env : 'm vartype hole_env -> 'm vartype env
    val variable_hole_env_of_hole_env : 'm vartype hole_env -> 'm vartype hole_env
    val print_env_of_hole_env : 'm vartype hole_env -> 'm vartype F.print_env

    val env_of_hole_env     : 'm vartype hole_env -> 'm vartype env 
    val add_assumption_hole : 'm vartype hole_env -> string -> 'm vartype F.formula -> 'm vartype hole_env
    val add_theorem_hole    : 'm vartype hole_env -> string -> 'm vartype theorem -> 'm vartype hole_env
    val add_variable_hole   : 'm vartype hole_env -> string -> 'm s vartype hole_env
    val get_assumption_hole : 'm vartype hole_env -> string -> 'm vartype theorem option 
    val get_variable_hole   : 'm vartype hole_env -> string  -> 'm vartype option
    val by_assumption_hole  : 'm vartype hole_env -> string -> ('m vartype F.formula * 'm vartype theorem) option
    val fv_env_hole         : 'm vartype hole_env -> string list 
    val is_in_fv_env_hole   : 'm vartype hole_env -> string -> bool
    val is_in_fv_formula_hole : 'm vartype hole_env -> 'm vartype F.formula -> string -> bool
    val move_variable_to_z_hole_and_up : 'm vartype hole_env -> 'm vartype F.formula -> string -> 'm s vartype hole_env * 'm s vartype F.formula

    type 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    : 'm vartype theorem -> 'm vartype proof_tactic
    | Hole       : 'm vartype hole_env * 'm vartype F.formula -> 'm vartype proof_tactic
    | Generalize : string * 'm s vartype proof -> 'm vartype proof_tactic
    | Specialize : 'm vartype proof * 'm vartype F.term -> 'm vartype proof_tactic
    | ImpI       : 'm vartype proof * string -> 'm vartype proof_tactic
    | ImpE       : 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | BotE       : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | TopI       : 'm vartype proof_tactic
    | ConjI      : 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | ConjELeft  : 'm vartype proof -> 'm vartype proof_tactic
    | ConjERight : 'm vartype proof -> 'm vartype proof_tactic
    | DisjILeft  : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | DisjIRight : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | DisjE      : 'm vartype proof * 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | ExI        : string * 'm vartype proof * 'm s vartype F.formula * 'm vartype F.term -> 'm vartype proof_tactic
    | ExE        : 'm vartype proof * 'm s vartype proof -> 'm vartype proof_tactic
    and proof_any = Pf : 'm vartype proof -> proof_any
    
    val by_assumption : 'm vartype env -> string -> ('m vartype F.formula * 'm vartype theorem) option

    val proof_to_theorem : 'm vartype proof -> 'm vartype theorem
    val axiom_to_theorem : 'm vartype env -> T.axiom  -> 'm vartype theorem

    val new_proof : 'm vartype hole_env -> 'm vartype F.formula -> 'm vartype proof

    val pf_tree  : 'm vartype proof -> 'm vartype proof_tactic
  
    val debug_create_theorem : (string * 'm F.formula) list -> (string * 'm) list -> 'm F.formula -> 'm theorem 
    val debug_create_env : (string * 'm F.formula) list -> (string * 'm) list -> 'm env
      
end

module ProofZipper(T : Theory) : sig
  
  open T
  open Logic(T)
  open Theorem(T.L)(T.F)

  type (_, _) proof_ctx = 
  | Root          : ('a, 'a) proof_ctx
  | CtxGeneralize : ('a vartype, 'm vartype) proof_ctx * string -> ('a vartype, ('m s) vartype) proof_ctx
  | CtxSpecialize : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.term -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpI       : ('a vartype, 'm vartype) proof_ctx * string -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpELeft   : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpERight  : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxBotE       : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjILeft  : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjIRight : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjELeft  : ('a vartype, 'm vartype) proof_ctx -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjERight : ('a vartype, 'm vartype) proof_ctx -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjILeft  : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjIRight : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjEFirst : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjESecond : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjEThird : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxExI        : ('a vartype, 'm vartype) proof_ctx * string * 'm s vartype F.formula * 'm vartype F.term -> ('a vartype, 'm vartype) proof_ctx
  | CtxExELeft    : ('a vartype, 'm vartype) proof_ctx * 'm s vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxExERight   : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, ('m s) vartype) proof_ctx

  and ('a, 'm) proof_zipper = ('a, 'm) proof_ctx * 'm proof
  and 'a proof_zipper_any = Z : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any


  val get_ctx    : ('a vartype, 'm vartype) proof_zipper -> ('a vartype, 'm vartype) proof_ctx
  val get_pf     : ('a vartype, 'm vartype) proof_zipper -> 'm vartype proof
  val go_up      : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option 
  val goto_root  : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any
  val go_down    : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option
  val go_left    : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option
  val go_right   : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option
  val first_hole : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option 
  val next_after : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option 
  val next_hole  : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any option
  val to_goal    : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any
  val goal       : ('a vartype, 'm vartype) proof_zipper -> ('m vartype hole_env * 'm vartype F.formula) option
  val qed        : 'a vartype proof_zipper_any  -> 'a vartype theorem
  val pp_print_proof_zipper : Format.formatter -> 'a vartype proof_zipper_any -> unit

end
