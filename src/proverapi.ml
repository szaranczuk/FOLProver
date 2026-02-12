open Logic
open Prover

module ProverAPI(T : Theory) = struct
  module Kernel = ProverKernel(T)
  module PZ = ProofZipper(T)
  module Parser = Parse_formulas.Make(T.L)(T.F)
  open Theorem(T.L)(T.F)
  open Logic(T)
  
  type formula = string
  type interactive_proof = IP : 'a Nat.vartype PZ.proof_zipper_any -> interactive_proof
  type loc_thm = formula * interactive_proof

  let loc_thm_validate env thm =
    let (f, IP pf) = thm in
    try 
      (Parser.parse_formula_env_exn env f |> T.F.string_of_formula_raw) = (th_consequence (PZ.qed pf) |> T.F.string_of_formula_raw)
    with _ -> failwith ("Proof of theorem is not valid")

  let proof (fv : string list) (assumptions : (string * formula) list) (consequence : formula) : interactive_proof =
    let (Env env) = List.fold_left (fun (Env env) name -> Env (add_variable env name)) (Env empty_env) fv in
    let assumptions = List.map (fun (name, f) -> (name, Parser.parse_formula_env_exn env f)) assumptions in
    let thms = List.fold_left (fun env (name, f) -> add_assumption_hole env name f) ([], env) assumptions in
    let consequence = Parser.parse_formula_env_exn env consequence in
    IP (PZ.Z (PZ.Root, new_proof thms consequence))
    
  let exact f (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    let f = Parser.parse_formula_env_exn (variable_env_of_hole_env env) f in
    IP (Kernel.apply f pf)
  let apply f pf = exact f pf

  let exact_assm assm_name (IP pf) = IP (Kernel.apply_assm assm_name pf)
  let apply_assm assm_name pf = exact_assm assm_name pf
  
  (* TODO: Think how to do it better *)
  let apply_thm (th : loc_thm) (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    if loc_thm_validate (variable_env_of_hole_env env) th then
      let f = Parser.parse_formula_env_exn (variable_env_of_hole_env env) (fst th) in
      let fthm = debug_create_theorem [] (variable_env_of_hole_env env |> env_variables_to_list) f in
      IP (Kernel.apply_thm fthm pf)
    else failwith "Given proof is not a correct proof for the given formula"

  
  let specialize_assm assm_name t (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    IP (Kernel.specialize_assm assm_name t pf)
  let specialize_at_assm assm_name new_th_name t (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    IP (Kernel.specialize_at_assm assm_name new_th_name t pf)

  let generalize_assm assm_name var_name (IP (PZ.Z pf)) = IP (Kernel.generalize_assm assm_name var_name pf)

  let split (IP (PZ.Z pf)) = IP (Kernel.split_conj pf)
  let left assm_name (IP (PZ.Z pf)) = IP (Kernel.conj_left_assm assm_name pf)
  let right assm_name (IP (PZ.Z pf)) = IP (Kernel.conj_right_assm assm_name pf)

  let inleft (IP (PZ.Z pf)) = IP (Kernel.inleft pf)
  let inright (IP (PZ.Z pf)) = IP (Kernel.inright pf)
  let cases assm_name case_left_name case_right_name (IP (PZ.Z pf)) = IP (Kernel.disj_cases_assm assm_name case_left_name case_right_name pf)
  
  let use_assm assm_name t (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    IP (Kernel.use_assm assm_name t pf)

  let use t (IP (PZ.Z pf)) = let (env, _) = PZ.goal pf |> Option.get in
    let t = Parser.parse_term_env_exn (variable_env_of_hole_env env) t in
    IP (Kernel.use t pf)

  let have assm_name case_name (IP (PZ.Z pf)) = IP (Kernel.ex_have_assm assm_name case_name pf)

  let trivial (IP (PZ.Z pf)) = IP (Kernel.intro_true pf)
  
  let intro name (IP pf) = IP (Kernel.intro name pf)
  
  let have_axiom ax name (IP (PZ.Z pf)) = (IP (Kernel.intro_axiom ax name pf))

  let qed (IP pf) = Th (PZ.qed pf)
  let pp_print_interactive_proof fmtr (IP pf) = PZ.pp_print_proof_zipper fmtr pf
    
  
end
