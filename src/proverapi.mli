open Logic
open Prover

module ProverAPI(T : Theory) : sig
  open ProofZipper(T)
  type formula = string
  module Kernel : module type of ProverKernel(T)
  module PZ : module type of ProofZipper(T)
  val proof : string list -> (string * formula) list -> formula -> proof_zipper_any
end