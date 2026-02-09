open Logic
open Prover

module ProverAPI(T : Theory) = struct
  module Kernel = ProverKernel(T)
  module PZ = ProofZipper(T)
  module Parser = Parse_formulas.Make(T.L)(T.F)
  open Theorem(T.L)(T.F)
  open Logic(T)
  
  type formula = string
  
  let proof (fv : string list) (assumptions : (string * formula) list) (consequence : formula) : PZ.proof_zipper_any =
    let (Z env) = List.fold_left (fun (Z env) name -> Z (add_variable env name)) (Z empty_env) fv in
    let assumptions = List.map (fun (name, f) -> (name, Parser.parse_formula_env_exn env f)) assumptions in
    let thms = List.fold_left (fun env (name, f) -> add_assumption_hole env name f) ([], env) assumptions in
    let consequence = Parser.parse_formula_env_exn env consequence in
    PZ.Z (PZ.Root, new_proof thms consequence)
end
