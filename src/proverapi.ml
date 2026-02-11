open Logic
open Prover

module ProverAPI(T : Theory) = struct
  module Kernel = ProverKernel(T)
  module PZ = ProofZipper(T)
  module Parser = Parse_formulas.Make(T.L)(T.F)
  open Theorem(T.L)(T.F)
  open Logic(T)
  
  type formula = string
  type interactive_proof = PZ.proof_zipper_any

  let proof (fv : string list) (assumptions : (string * formula) list) (consequence : formula) : interactive_proof =
    let (Z env) = List.fold_left (fun (Z env) name -> Z (add_variable env name)) (Z empty_env) fv in
    let assumptions = List.map (fun (name, f) -> (name, Parser.parse_formula_env_exn env f)) assumptions in
    let thms = List.fold_left (fun env (name, f) -> add_assumption_hole env name f) ([], env) assumptions in
    let consequence = Parser.parse_formula_env_exn env consequence in
    PZ.Z (PZ.Root, new_proof thms consequence)
    
  let exact f (PZ.Z pf) = let (env, _) = PZ.goal pf |> Option.get in
    let f = Parser.parse_formula_env_exn (variable_env_of_hole_env env) f in
    Kernel.apply f pf
  let apply f pf = exact f pf

  let exact_assm assm_name pf = Kernel.apply_assm assm_name pf
  let apply_assm assm_name pf = exact_assm assm_name pf
  
  let specialize assm_name t (PZ.Z pf) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    Kernel.specialize_assm assm_name t pf

  let generalize assm_name var_name (PZ.Z pf) = Kernel.generalize_assm assm_name var_name pf

  let split (PZ.Z pf) = Kernel.split_conj pf
  let left assm_name (PZ.Z pf) = Kernel.conj_left_assm assm_name pf
  let right assm_name (PZ.Z pf) = Kernel.conj_right_assm assm_name pf

  let inleft (PZ.Z pf) = Kernel.inleft pf
  let inright (PZ.Z pf) = Kernel.inright pf
  let cases assm_name case_left_name case_right_name (PZ.Z pf) = Kernel.disj_cases_assm assm_name case_left_name case_right_name pf
  
  let use_assm assm_name t (PZ.Z pf) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    Kernel.use_assm assm_name t pf

  let use t (PZ.Z pf) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    Kernel.use t pf

  let have assm_name case_name (PZ.Z pf) = Kernel.ex_have_assm assm_name case_name pf

  let trivial (PZ.Z pf) = Kernel.intro_true pf
  
  let intro name pf = Kernel.intro name pf
  
  let have_axiom ax name (PZ.Z pf) = (Kernel.intro_axiom ax name pf)
    
  
end
