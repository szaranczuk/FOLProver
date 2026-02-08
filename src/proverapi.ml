open Logic
open Prover

module ProverAPI(T : Theory) = struct
  module Kernel = ProverKernel(T)
  module PZ = ProofZipper(T)
  
  type formula = string
  
  let proof (fv : string list) (assumptions : formula list) (consequence : formula) =
    let _ = fv in
    let _ = assumptions in
    let _ = consequence in
    failwith "TODO: ProverAPI.proof"
end
