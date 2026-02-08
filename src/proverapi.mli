open Logic

module ProverAPI(T : Theory) : sig
  open ProofZipper(T)
  type formula = string
  val proof : string list -> (string * formula) list -> formula -> proof_zipper_any
end