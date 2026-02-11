open Nat
open Formulas

module Theorem (L : Language) (F : module type of Formulas(L)) : sig

    type 'm env 
    and env_any = Z : 'm vartype env -> env_any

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

  type _ proof_ctx = 
  | Root
  | CtxGeneralize : 'm vartype proof_ctx * string -> ('m s) vartype proof_ctx
  | CtxSpecialize : 'm vartype proof_ctx * 'm vartype F.term -> 'm vartype proof_ctx
  | CtxImpI       : 'm vartype proof_ctx * string -> 'm vartype proof_ctx
  | CtxImpELeft   : 'm vartype proof_ctx * 'm vartype proof -> 'm vartype proof_ctx
  | CtxImpERight  : 'm vartype proof_ctx * 'm vartype proof -> 'm vartype proof_ctx
  | CtxBotE       : 'm vartype proof_ctx * 'm vartype F.formula -> 'm vartype proof_ctx
  | CtxConjILeft  : 'm vartype proof_ctx * 'm vartype proof -> 'm vartype proof_ctx
  | CtxConjIRight : 'm vartype proof_ctx * 'm vartype proof -> 'm vartype proof_ctx
  | CtxConjELeft  : 'm vartype proof_ctx -> 'm vartype proof_ctx
  | CtxConjERight : 'm vartype proof_ctx -> 'm vartype proof_ctx
  | CtxDisjILeft  : 'm vartype proof_ctx * 'm vartype F.formula -> 'm vartype proof_ctx
  | CtxDisjIRight : 'm vartype proof_ctx * 'm vartype F.formula -> 'm vartype proof_ctx
  | CtxDisjEFirst : 'm vartype proof_ctx * 'm vartype proof * 'm vartype proof -> 'm vartype proof_ctx
  | CtxDisjESecond : 'm vartype proof_ctx * 'm vartype proof * 'm vartype proof -> 'm vartype proof_ctx
  | CtxDisjEThird : 'm vartype proof_ctx * 'm vartype proof * 'm vartype proof -> 'm vartype proof_ctx
  | CtxExI        : 'm vartype proof_ctx * string * 'm s vartype F.formula * 'm vartype F.term -> 'm vartype proof_ctx
  | CtxExELeft    : 'm vartype proof_ctx * 'm s vartype proof -> 'm vartype proof_ctx
  | CtxExERight   : 'm vartype proof_ctx * 'm vartype proof -> ('m s) vartype proof_ctx

  and 'm proof_zipper = 'm proof_ctx * 'm proof
  and proof_zipper_any = Z : 'm vartype proof_zipper -> proof_zipper_any


  val get_ctx    : 'm vartype proof_zipper -> 'm vartype proof_ctx
  val get_pf     : 'm vartype proof_zipper -> 'm vartype proof
  val go_up      : 'm vartype proof_zipper -> proof_zipper_any option 
  val goto_root  : 'm vartype proof_zipper -> proof_zipper_any
  val go_down    : 'm vartype proof_zipper -> proof_zipper_any option
  val go_left    : 'm vartype proof_zipper -> proof_zipper_any option
  val go_right   : 'm vartype proof_zipper -> proof_zipper_any option
  val first_hole : 'm vartype proof_zipper -> proof_zipper_any option 
  val next_after : 'm vartype proof_zipper -> proof_zipper_any option 
  val next_hole  : 'm vartype proof_zipper -> proof_zipper_any option
  val to_goal    : 'm vartype proof_zipper -> proof_zipper_any
  val goal       : 'm vartype proof_zipper -> ('m vartype hole_env * 'm vartype F.formula) option
  val qed        : proof_zipper_any  -> theorem_any
  val pp_print_proof_zipper : Format.formatter -> proof_zipper_any -> unit

end
