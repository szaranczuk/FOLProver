open Nat
open Formulas

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    type axiom
    val axiom : axiom -> F.cformula
end

module Logic (T : Theory) : sig
  
    module L : module type of T.L
    module F : module type of T.F

    type 'm env 
    and env_any = Z : 'm env -> env_any

    type 'm theorem 
    type theorem_any = Th : 'm theorem -> theorem_any
    and 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    : 'm theorem -> 'm proof_tactic
    | Hole       : 'm s env * 'm s F.formula -> 'm s proof_tactic
    | Generalize : string * 'm s proof -> 'm proof_tactic
    | Specialize : 'm proof * 'm F.term -> 'm proof_tactic
    | ImpI       : 'm proof * string -> 'm proof_tactic
    | ImpE       : 'm proof * 'm proof -> 'm proof_tactic
    | BotE       : 'm proof * 'm F.formula -> 'm proof_tactic 
    and proof_any = Pf : 'm proof -> proof_any
    
    val add_assumption : 'm s env -> string -> 'm s F.formula -> 'm s env
    val add_variable   : 'm s env -> string -> 'm s s env
    val get_assumption : 'm env -> string -> 'm F.formula option
    val by_assumption : 'm s env -> string -> ('m s F.formula * 'm s theorem) option

    val new_proof : 'm s env -> 'm s F.formula -> 'm s proof

    val pf_tree  : 'm proof -> 'm proof_tactic

    val env_formulas_to_list : 'm env -> (string * 'm F.formula) list
    val env_variables_to_list : 'm env -> (string * 'm) list
  
    val debug_create_theorem : (string * 'm F.formula) list -> (string * 'm) list -> 'm F.formula -> 'm theorem 
    val debug_create_env : (string * 'm F.formula) list -> (string * 'm) list -> 'm env
    val pp_print_theorem : Format.formatter -> theorem_any -> unit
      
end

module ProofZipper(T : Theory) : sig
  
  module PLogic : module type of Logic(T)
  module L : module type of T.L
  module F : module type of T.F

  open PLogic

  type _ proof_ctx = 
  | Root
  | CtxGeneralize : 'm s proof_ctx * string -> ('m s s) proof_ctx
  | CtxSpecialize : 'm s proof_ctx * 'm s F.term -> 'm s proof_ctx
  | CtxImpI       : 'm s proof_ctx * string -> 'm s proof_ctx
  | CtxImpELeft   : 'm s proof_ctx * 'm s proof -> 'm s proof_ctx
  | CtxImpERight  : 'm s proof_ctx * 'm s proof -> 'm s proof_ctx
  | CtxBotE       : 'm s proof_ctx * 'm s F.formula -> 'm s proof_ctx

  and 'm proof_zipper = 'm proof_ctx * 'm proof
  and proof_zipper_any = Z : 'm s proof_zipper -> proof_zipper_any


  val get_ctx    : 'm proof_zipper -> 'm proof_ctx
  val get_pf     : 'm proof_zipper -> 'm proof
  val go_up      : 'm s proof_zipper -> proof_zipper_any option 
  val goto_root  : 'm s proof_zipper -> proof_zipper_any
  val go_down    : 'm s proof_zipper -> proof_zipper_any option
  val go_left    : 'm s proof_zipper -> 'm s proof_zipper option 
  val go_right   : 'm s proof_zipper -> 'm s proof_zipper option
  val first_hole : 'm s proof_zipper -> proof_zipper_any option 
  val next_after : 'm s proof_zipper -> proof_zipper_any option 
  val next_hole  : 'm s proof_zipper -> proof_zipper_any option
  val goal       : 'm s proof_zipper -> ('m s env * 'm s F.formula) option
  val pp_print_proof_zipper : Format.formatter -> proof_zipper_any -> unit

end
