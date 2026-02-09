open Logic
open Nat

module ProverKernel(T : Theory) = struct
  module L = T.L
  module F = T.F
  open Logic(T)
  open ProofZipper(T)
  open Theorem(T.L)(T.F)
  
  let intro (name : string) (zipper : proof_zipper_any) : proof_zipper_any = let Z zipper = zipper in 
    let ctx = get_ctx zipper in
    match goal zipper with
    | None -> failwith "intro"
    | Some (env, (Imp(f, g))) -> Z (CtxImpI (ctx, name), new_proof (add_assumption_hole env name f) g)
    | Some (env, (Forall(x, f))) -> Z (CtxGeneralize (ctx, x), new_proof (add_variable_hole env name) f)
    | _ -> failwith "intro"
    
  let rec aux_apply (env : 'm vartype hole_env) (phi : 'm vartype F.formula) (f : 'm vartype F.formula) (f_pf : 'm vartype proof) ((ctx, pf) : 'm vartype proof_zipper) =
    match f with
    | f when f = phi -> (ctx, f_pf)
    | Bot -> (ctx, BotE (f_pf, phi))
    | Imp(a, b) -> 
        let newpf_node = ImpE(f_pf, new_proof env a) in
        begin match b with
        | Imp(c, _) -> 
            aux_apply env phi b newpf_node (ctx, new_proof env c)
        | _ -> aux_apply env phi b newpf_node (ctx, pf)
        end
    | _ -> failwith "apply"


(* TODO: is_subset *)
let is_subset (_ : 'm env) (_ : 'm env) : bool = true
    

(* TODO: finding goal can be written in monadic style *)

let apply f pf =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply"
    in aux_apply env phi f (new_proof env f) pf |> to_goal

let apply_assm (name : string) ((Z pf) : proof_zipper_any) : proof_zipper_any =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply_assm"
    in match by_assumption_hole env name with
    | Some (f, th) -> aux_apply env phi f (Theorem th) pf |> to_goal
    | None -> failwith "apply_assm invalid name"

let apply_thm (thm : 'm theorem) (pf : 'm proof_zipper) : proof_zipper_any =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply_thm"
    in if is_subset (th_assumptions thm) (env_of_hole_env env) then 
        aux_apply env phi (th_consequence thm) (Theorem(thm)) pf |> to_goal else failwith "apply_thm"
        
let specialize_aux (f : 'm F.formula) (f_pf : 'm proof) (t : 'm F.term) (pf : 'm proof_zipper) : proof_zipper_any =
    let (_, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize"
    in let ctx = get_ctx pf in
    match f with
    | Forall(_, f) -> 
        begin match F.subst_first_and_down t f with
        | f when f = phi -> (CtxSpecialize(ctx, t), f_pf) |> to_goal
        | _ -> failwith "specialize"
        end
    | _ -> failwith "specialize"

let specialize (f : 'm F.formula) (t : 'm F.term) (pf : 'm proof_zipper) = 
    let (env, _) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize"
    in specialize_aux f (new_proof env f) t pf

let specialize_assm (name : string) (t : 'm F.term) (pf : 'm proof_zipper) = 
    let (env, _) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize"
    in match by_assumption_hole env name with
    | Some (f, thm) -> specialize_aux f (Theorem(thm)) t pf
    | None -> failwith "specialize_assm"

let generalize_assm (assm_name : string) (var_name : string) (pf : 'm proof_zipper) : proof_zipper_any =
    let (env, f) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | Forall(name', g) ->
        let (env, _) = move_variable_to_z_hole_and_up env f name' in
        begin match get_assumption_hole env assm_name with
        | Some th -> 
            if is_in_fv_env (th_assumptions th) var_name then 
                failwith "generalize_assm: free variable occurs"
            else 
                if g = th_consequence th then
                    (CtxGeneralize (ctx, var_name), Theorem(th)) |> to_goal
                else failwith ("formulas don't match, expected:\n" ^ (F.string_of_formula (print_env_of_hole_env env) g) ^ "\nrecieved:\n" ^ (F.string_of_formula (print_env_of_hole_env env) (th_consequence th)))
                    
        | _ -> failwith ("generalize: assumption '" ^ assm_name ^ "' not found")
                end
    | _ -> failwith "generalize: goal dont match"
end