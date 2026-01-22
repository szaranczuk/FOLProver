open Nat
open Formulas

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    type axiom
    val axiom : axiom -> F.cformula
end

module Logic (T : Theory) : sig
    type theorem 
  
    module L : module type of T.L
    module F : module type of T.F

    type 'm env 
    and 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    of theorem
    | Hole       : 'm env * 'm F.formula -> 'm proof_tactic
    | Generalize : string * 'm s proof -> 'm proof_tactic
    | Specialize : 'm proof * 'm F.term -> 'm proof_tactic
    | ImpI       : 'm proof -> 'm proof_tactic
    | ImpE       : 'm proof * 'm proof -> 'm proof_tactic
    | BotE       : 'm proof -> 'm proof_tactic
    and proof_any = Pf : 'm proof -> proof_any
    
    val pf_tree  : 'm proof -> 'm proof_tactic
    val pp_proof : 'm proof -> string
end

module ProofZipper(T : Theory) : sig
  
  module PLogic : module type of Logic(T)
  module L : module type of T.L
  module F : module type of T.F

  open PLogic

  type _ proof_ctx = 
  | Root
  | CtxGeneralize : 'm proof_ctx * string -> ('m s) proof_ctx
  | CtxSpecialize : 'm proof_ctx * 'm F.term -> 'm proof_ctx
  | CtxImpI       : 'm proof_ctx -> 'm proof_ctx
  | CtxImpELeft   : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxImpERight  : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxBotE       : 'm proof_ctx -> 'm proof_ctx

  and 'm proof_zipper = 'm proof_ctx * 'm proof
  and proof_zipper_any = Z : 'm proof_zipper -> proof_zipper_any

  val get_ctx    : 'm proof_zipper -> 'm proof_ctx
  val get_pf     : 'm proof_zipper -> 'm proof
  val go_up      : 'm proof_zipper -> proof_zipper_any option 
  val go_down    : 'm proof_zipper -> proof_zipper_any option
  val go_left    : 'm proof_zipper -> 'm proof_zipper option 
  val go_right   : 'm proof_zipper -> 'm proof_zipper option
  val first_hole : 'm proof_zipper -> proof_zipper_any option 
  val next_after : 'm proof_zipper -> proof_zipper_any option 
  val next_hole  : 'm proof_zipper -> proof_zipper_any option

end