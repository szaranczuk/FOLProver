open Nat
open Formulas

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    type axiom
    val axiom : axiom -> F.cformula
end

module Theorem (L : Language) (F : module type of Formulas(L)) : sig

    type 'm env 
    and env_any = Z : 'm env -> env_any

    type 'm theorem 
    type theorem_any = Th : 'm theorem -> theorem_any
    
    val empty_env : zero env
    val add_assumption : 'm env -> string -> 'm F.formula -> 'm env
    val add_variable   : 'm env -> string -> 'm s env
    val get_assumption : 'm env -> string -> 'm F.formula option
    val get_variable   : 'm env -> string -> 'm option
    val env_formulas_to_list : 'm env -> (string * 'm F.formula) list
    val env_variables_to_list : 'm env -> (string * 'm) list
    val is_in_fv_env : 'm env -> string -> bool 
    val is_in_fv_formula : 'm env -> 'm F.formula -> string -> bool
    val move_variable_to_z : 'm s env -> 'm s F.formula -> string -> 'm s env * 'm s F.formula
    val th_assumptions : 'm theorem -> 'm env 
    val th_consequence : 'm theorem -> 'm F.formula 
    val pp_print_theorem : Format.formatter -> theorem_any -> unit

end

module Logic (T : Theory) : sig
  
    module L : module type of T.L
    module F : module type of T.F
    open Theorem(T.L)(T.F)

    type 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    : 'm theorem -> 'm proof_tactic
    | Hole       : 'm env * 'm F.formula -> 'm proof_tactic
    | Generalize : string * 'm s proof -> 'm proof_tactic
    | Specialize : 'm proof * 'm F.term -> 'm proof_tactic
    | ImpI       : 'm proof * string -> 'm proof_tactic
    | ImpE       : 'm proof * 'm proof -> 'm proof_tactic
    | BotE       : 'm proof * 'm F.formula -> 'm proof_tactic
    | TopI       : 'm proof_tactic
    | ConjI      : 'm proof * 'm proof -> 'm proof_tactic
    | ConjELeft  : 'm proof -> 'm proof_tactic
    | ConjERight : 'm proof -> 'm proof_tactic
    | DisjILeft  : 'm proof * 'm F.formula -> 'm proof_tactic
    | DisjIRight : 'm proof * 'm F.formula -> 'm proof_tactic
    | DisjE      : 'm proof * 'm proof * 'm proof -> 'm proof_tactic
    | ExI        : string * 'm proof * 'm s F.formula * 'm F.term -> 'm proof_tactic
    | ExE        : 'm proof * 'm s proof -> 'm proof_tactic
    and proof_any = Pf : 'm proof -> proof_any
    
    val by_assumption : 'm env -> string -> ('m F.formula * 'm theorem) option

    val proof_to_theorem : 'm proof -> 'm theorem
    val axiom_to_theorem : T.axiom  -> zero theorem

    val new_proof : 'm env -> 'm F.formula -> 'm proof

    val pf_tree  : 'm proof -> 'm proof_tactic
  
    val debug_create_theorem : (string * 'm F.formula) list -> (string * 'm) list -> 'm F.formula -> 'm theorem 
    val debug_create_env : (string * 'm F.formula) list -> (string * 'm) list -> 'm env
      
end

module ProofZipper(T : Theory) : sig
  
  module PLogic : module type of Logic(T)
  module L : module type of T.L
  module F : module type of T.F

  open PLogic
  open Theorem(T.L)(T.F)

  type _ proof_ctx = 
  | Root
  | CtxGeneralize : 'm proof_ctx * string -> ('m s) proof_ctx
  | CtxSpecialize : 'm proof_ctx * 'm F.term -> 'm proof_ctx
  | CtxImpI       : 'm proof_ctx * string -> 'm proof_ctx
  | CtxImpELeft   : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxImpERight  : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxBotE       : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxConjILeft  : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxConjIRight : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxConjELeft  : 'm proof_ctx -> 'm proof_ctx
  | CtxConjERight : 'm proof_ctx -> 'm proof_ctx
  | CtxDisjILeft  : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxDisjIRight : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxDisjEFirst : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxDisjESecond : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxDisjEThird : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxExI        : 'm proof_ctx * string * 'm s F.formula * 'm F.term -> 'm proof_ctx
  | CtxExELeft    : 'm proof_ctx * 'm s proof -> 'm proof_ctx
  | CtxExERight   : 'm proof_ctx * 'm proof -> ('m s) proof_ctx

  and 'm proof_zipper = 'm proof_ctx * 'm proof
  and proof_zipper_any = Z : 'm proof_zipper -> proof_zipper_any


  val get_ctx    : 'm proof_zipper -> 'm proof_ctx
  val get_pf     : 'm proof_zipper -> 'm proof
  val go_up      : 'm proof_zipper -> proof_zipper_any option 
  val goto_root  : 'm proof_zipper -> proof_zipper_any
  val go_down    : 'm proof_zipper -> proof_zipper_any option
  val go_left    : 'm proof_zipper -> proof_zipper_any option
  val go_right   : 'm proof_zipper -> proof_zipper_any option
  val first_hole : 'm proof_zipper -> proof_zipper_any option 
  val next_after : 'm proof_zipper -> proof_zipper_any option 
  val next_hole  : 'm proof_zipper -> proof_zipper_any option
  val to_goal    : 'm proof_zipper -> proof_zipper_any
  val goal       : 'm proof_zipper -> ('m env * 'm F.formula) option
  val qed        : proof_zipper_any  -> theorem_any
  val pp_print_proof_zipper : Format.formatter -> proof_zipper_any -> unit

end
