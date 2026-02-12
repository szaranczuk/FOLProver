open Logic
open Prover

module ProverAPI(T : Theory) : sig
  open ProofZipper(T)
  type formula = string
  module Kernel : module type of ProverKernel(T)
  module PZ : module type of ProofZipper(T)
  open Theorem(T.L)(T.F)

  type interactive_proof = IP : 'a Nat.vartype proof_zipper_any -> interactive_proof
  type loc_thm = formula * interactive_proof

  val proof : string list -> (string * formula) list -> formula -> interactive_proof

  val exact : string -> interactive_proof -> interactive_proof
  val apply : string -> interactive_proof -> interactive_proof
  val exact_assm : string -> interactive_proof -> interactive_proof
  val apply_assm : string -> interactive_proof -> interactive_proof
  val apply_thm : loc_thm -> interactive_proof -> interactive_proof
  
  val specialize_assm : string -> string -> interactive_proof -> interactive_proof
  val specialize_at_assm : string -> string -> string -> interactive_proof -> interactive_proof
  val generalize_assm : string -> string -> interactive_proof -> interactive_proof

  val split : interactive_proof -> interactive_proof
  val left : string -> interactive_proof -> interactive_proof
  val right : string -> interactive_proof -> interactive_proof

  val inleft : interactive_proof -> interactive_proof
  val inright : interactive_proof -> interactive_proof
  val cases : string -> string -> string -> interactive_proof -> interactive_proof

  val use_assm : string -> string -> interactive_proof -> interactive_proof
  val use : string -> interactive_proof -> interactive_proof
  val have : string -> string -> interactive_proof -> interactive_proof
  val trivial : interactive_proof -> interactive_proof

  val intro : string -> interactive_proof -> interactive_proof
  val have_axiom : T.axiom -> string -> interactive_proof -> interactive_proof

  val qed : interactive_proof -> theorem_any
  val pp_print_interactive_proof : Format.formatter -> interactive_proof -> unit
end
