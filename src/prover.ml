open Logic
open Nat

module ProverKernel(T : Theory) = struct
  open T
  open Logic(T)
  open ProofZipper(T)
  open Theorem(T.L)(T.F)
  
  let intro name zipper = let Z zipper = zipper in 
    let ctx = get_ctx zipper in
    match goal zipper with
    | None -> failwith "intro"
    | Some (env, (Imp(f, g))) -> Z (CtxImpI (ctx, name), new_proof (add_assumption_hole env name f) g)
    | Some (env, (Forall(_, f))) -> Z (CtxGeneralize (ctx, name), new_proof (add_variable_hole env name) f)
    | _ -> failwith "intro"
    
  let rec aux_apply (env : 'm vartype hole_env) (phi : 'm vartype F.formula) (f : 'm vartype F.formula) (f_pf : 'm vartype proof) ((ctx, pf) : ('a, 'm vartype) proof_zipper) =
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

let apply_assm (name : string) (Z pf) =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply_assm"
    in match by_assumption_hole env name with
    | Some (f, th) -> aux_apply env phi f (Theorem th) pf |> to_goal
    | None -> failwith "apply_assm invalid name"

let apply_thm (thm : 'm theorem) pf =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply_thm"
    in if is_subset (th_assumptions thm) (env_of_hole_env env) then 
        aux_apply env phi (th_consequence thm) (Theorem(thm)) pf |> to_goal else failwith "apply_thm"
        
let specialize_aux (f : 'm F.formula) (f_pf : 'm proof) (t : 'm F.term) pf =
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

let specialize (f : 'm F.formula) (t : 'm F.term) pf =
    let (env, _) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize"
    in specialize_aux f (new_proof env f) t pf
        

let specialize_assm (name : string) (t : 'm F.term) pf =
    let (env, _) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize"
    in match by_assumption_hole env name with
    | Some (f, thm) -> specialize_aux f (Theorem(thm)) t pf
    | None -> failwith "specialize_assm"

(*let specialize_at_assm (assm_name : string) (new_th_name : string) (t : 'm F.term) pf =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize_at_assm"
    in let ctx = get_ctx pf in
    match get_assumption_hole env assm_name with
    | Some thm -> 
        begin match th_consequence thm with
        | Forall(_, f) -> 
                let (Z pf') = new_proof (("h1", thm), variable_env_of_hole_env env) (F.subst_first_and_down t f)
                in let pf' = specialize_assm "h1" t pf' in
                begin match qed pf' with
                | Th th -> (Z (ctx, Hole(add_theorem_hole env new_th_name th, phi)) : proof_zipper_any)
                end
        | _ -> failwith ""
        end
    | None -> failwith ""*)

let generalize_assm (assm_name : string) (var_name : string) pf =
    let (env, f) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "specialize: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | Forall(_, g) ->
        let (env, _) = move_variable_to_z_hole_and_up env f var_name in
        begin match get_assumption_hole env assm_name with
        | Some th -> 
            if is_in_fv_env (th_assumptions th) var_name then 
                failwith ("generalize_assm: free variable '" ^ var_name ^ "'occurs")
            else 
                if g = th_consequence th then
                    (CtxGeneralize (ctx, var_name), Theorem(th)) |> to_goal
                else failwith ("formulas don't match\nexpected:\n" ^ (F.string_of_formula_raw g) ^ "\nrecieved:\n" ^ (F.string_of_formula_raw (th_consequence th)))
                    
        | None -> failwith ("generalize: assumption '" ^ assm_name ^ "' not found")
                end
    | _ -> failwith "generalize: goal don't match"
        
let split_conj pf =
    let (env, f) =
        match goal pf with
        | Some g -> g
        | None -> failwith "split_conj: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | And(a, b) ->
        Z (CtxConjILeft (ctx, Hole(env, b)), Hole(env, a))
    | _ -> failwith "split_conj: goal don't match"

let conj_left_assm (assm_name : string) pf =
    let (env, f) =
        match goal pf with
        | Some g -> g
        | None -> failwith "split_conj: goal not selected"
    in let ctx = get_ctx pf in
    match get_assumption_hole env assm_name with
    | None -> failwith ("generalize: assumption '" ^ assm_name ^ "' not found")
    | Some th ->
        begin match th_consequence th with
        | And(a, _) when a = f ->
            Z (CtxConjELeft ctx, Theorem th)
        | And (a, _) -> failwith ("conj_left_assm: goal don't match\nexpected:\n" ^ F.string_of_formula_raw f ^ "\nrecieved:\n" ^ F.string_of_formula_raw a)
        | _ -> failwith "conj_left_assm: goal don't match"
        end
let conj_right_assm (assm_name : string) pf =
    let (env, f) =
        match goal pf with
        | Some g -> g
        | None -> failwith "split_conj: goal not selected"
    in let ctx = get_ctx pf in
    match get_assumption_hole env assm_name with
    | None -> failwith ("conj_right_assm: assumption '" ^ assm_name ^ "' not found")
    | Some th ->
        begin match th_consequence th with
        | And(_, a) when a = f ->
            Z (CtxConjERight ctx, Theorem th)
        | And (_, a) -> failwith ("conj_left_assm: goal don't match\nexpected:\n" ^ F.string_of_formula_raw f ^ "\nrecieved:\n" ^ F.string_of_formula_raw a)
        | _ -> failwith "conj_left_assm: goal don't match"
        end
let inleft pf =
    let (env, f) =
        match goal pf with
        | Some g -> g
        | None -> failwith "inleft: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | Or(a, b) ->
        Z (CtxDisjILeft (ctx, b), Hole(env, a))
    | _ -> failwith "inleft: goal don't match"

let inright pf =
    let (env, f) =
        match goal pf with
        | Some g -> g
        | None -> failwith "inright: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | Or(a, b) ->
        Z (CtxDisjIRight (ctx, a), Hole(env, b))
    | _ -> failwith "inright: goal don't match"

let disj_cases_aux (f : 'm F.formula) (f_pf : 'm proof) (case_left_name : string) (case_right_name : string) pf =
    let (env, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "disj_cases_aux: goal not selected"
    in let ctx = get_ctx pf in
    match f with
    | Or(a, b) -> 
        let env_left = add_assumption_hole env case_left_name a in
        let env_right = add_assumption_hole env case_right_name b in
        (CtxDisjEFirst (ctx, Hole (env_left, phi), Hole (env_right, phi)), f_pf) |> to_goal
    | _ -> failwith ("disj_cases_aux: formula is not disjunction")
        
let disj_cases_assm assm_name case_left_name case_right_name pf =
    let (env, _) =
        match goal pf with
        | Some g -> g
        | None -> failwith "disj_cases_aux: goal not selected"
    in
    match get_assumption_hole env assm_name with
    | None -> failwith ("disj_cases_assm: assumption '" ^ assm_name ^ "' not found")
    | Some th -> disj_cases_aux (th_consequence th) (Theorem th) case_left_name case_right_name pf
        
let use_aux f f_pf t pf =
    let (_, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "use_aux: goal not selected"
    in
    let ctx = get_ctx pf in
    match phi with
    | Exists (name, phi) ->
        if F.subst_first_and_down t phi = f then
            (CtxExI (ctx, name, phi, t), f_pf) |> to_goal
        else
            failwith "use_aux: formulas don't match"
    | _ -> failwith "use_aux: formula is not Exists(...)"

let use_assm assm_name t pf =
    let (env, _) =
        match goal pf with
        | Some g -> g
        | None -> failwith "use_assm: goal not selected"
    in
    match get_assumption_hole env assm_name with
    | None -> failwith ("use_assm: assumption '" ^ assm_name ^ "' not found")
    | Some th -> use_aux (th_consequence th) (Theorem th) t pf

let use t pf =
    let (env, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "use_assm: goal not selected"
    in
    match phi with
    | Exists (_, f) -> 
    let f = F.subst_first_and_down t f in
        use_aux f (new_proof env f) t pf
    | _ -> failwith "use_aux: formula is not Exists(...)"

let ex_have_aux (f : 'm F.formula) f_pf case_name pf =
    let (env, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "ex_have_aux: goal not selected"
    in
    let ctx = get_ctx pf in
    match f with
    | Exists(name, g) -> 
        let env' = add_variable_hole env name in
        let env' = add_assumption_hole env' case_name g in
        let phi' = F.up_formula phi in
        (CtxExELeft (ctx, Hole (env', phi')), f_pf) |> to_goal
    | _ -> failwith "ex_have_aux: formula is not Exists(...)"
        
let ex_have_assm assm_name case_name pf =
    let (env, _) =
        match goal pf with
        | Some g -> g
        | None -> failwith "ex_have_assm: goal not selected"
    in
    match get_assumption_hole env assm_name with
    | None -> failwith ("ex_have_assm: assumption '" ^ assm_name ^ "' not found")
    | Some th -> ex_have_aux (th_consequence th) (Theorem th) case_name pf
        
let intro_true pf = 
    let (_, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "intro_true: goal not selected"
    in let ctx = get_ctx pf in
    match phi with
    | Top -> (ctx, TopI) |> to_goal
    | _ -> failwith "intro_true: goal don't match"
        
let intro_axiom ax name pf =
    let (env, phi) =
        match goal pf with
        | Some g -> g
        | None -> failwith "intro_axiom: goal not selected"
    in let ctx = get_ctx pf
    in Z (ctx, Hole (add_theorem_hole env name (axiom_to_theorem (variable_env_of_hole_env env) ax), phi))
end