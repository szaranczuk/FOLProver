open Logic
open Prover

module ProverAPI(T : Theory) : sig
  open ProofZipper(T)
  type formula = string
  module Kernel : module type of ProverKernel(T)
  module PZ : module type of ProofZipper(T)

  type interactive_proof = PZ.proof_zipper_any

  val proof : string list -> (string * formula) list -> formula -> proof_zipper_any

  val exact : string -> interactive_proof -> interactive_proof
  val apply : string -> interactive_proof -> interactive_proof
  val exact_assm : string -> interactive_proof -> interactive_proof
  val apply_assm : string -> interactive_proof -> interactive_proof
  
  val specialize : string -> string -> interactive_proof -> interactive_proof
  val generalize : string -> string -> interactive_proof -> interactive_proof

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
  (*val have_axiom : 'm Nat.vartype T.axiom -> string -> interactive_proof -> interactive_proof*)
end
