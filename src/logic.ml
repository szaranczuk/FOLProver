(* In this code 'n s are like members of nat. We use GADT to validate formulas correctness *)
open Nat
open Formulas


module Theorem (L : Language) (F : module type of Formulas(L)) = struct

    (* TODO: Efficient environment *)
    type 'm env = (string * 'm F.formula) list * (string * 'm) list
    type env_any = Env : 'm vartype env -> env_any
  
    type 'm theorem = 'm env * 'm F.formula
    type theorem_any = Th : 'm vartype theorem -> theorem_any
  
    let empty_env : 'm vartype env = ([], [])
    let thm_top   : 'm vartype theorem = (empty_env, Top)


    (* TODO: Name collisions *)
    let add_assumption (env : 'm vartype env) (name : string) (f : 'm vartype F.formula) : 'm vartype env =
      let (xs, ys) = env in ((name, f)::xs, ys)

    let add_variable : type m. m vartype env -> string -> m s vartype env = fun env name ->
      let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.up_formula f)) xs, (name, (VType Z : m s vartype))::(List.map (fun (name, v) -> (name, lift_vartype v)) ys))
    
    let theorem_refl (env : 'm vartype env) (f : 'm vartype F.formula) (name : string) : 'm vartype theorem = let (_, vars) = env in (([(name, f)], vars), f)


    let env_formulas_to_list (env : 'm vartype env) : (string * 'm vartype F.formula) list = fst env
    let env_variables_to_list (env : 'm vartype env) : (string * 'm vartype) list = snd env

    let up_env (env : 'm vartype env) : 'm s vartype env = 
      let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.up_formula f)) xs, (List.map (fun (name, v) -> (name, lift_vartype v)) ys))

    let down_env (env : 'm s vartype env) : 'm vartype env = 
      let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.down_formula f)) xs, (List.map (fun (name, v) -> (name, lower_vartype v)) (List.tl ys)))
    
    let get_assumption (env : 'm vartype env) (name : string) : 'm vartype F.formula option = List.assoc_opt name (fst env)
    let get_variable (env : 'm vartype env) (name : string) : 'm vartype option = List.assoc_opt name (snd env)

    let variable_name (env : 'm vartype env) (variable : 'm vartype) : string option = List.assoc_opt variable (List.map Pair.swap (snd env))
  
    let fv_formula (env : 'm vartype env) (f : 'm vartype F.formula) : string list =
      let rec fv_term : type m. m vartype env -> m vartype F.term -> string list = fun env t ->
        match t with
        | Var x -> 
          begin match variable_name env x with
          | Some name -> [name]
          | None -> []
        end
        | Fun (_, xs) -> natlist_concat_map (fv_term env) xs
      in
      let rec go : type m. m vartype env -> m vartype F.formula -> string list = fun env f ->
        match f with
        | Top | Bot -> []
        | And (f1, f2) | Or (f1, f2) | Imp(f1, f2) -> (go env f1) @ (go env f2)
        | Forall (_, f) | Exists (_, f) -> go (up_env env) f
        | Rel (_, xs) -> natlist_concat_map (fv_term env) xs
    in go env f

    let fv_env (env : 'm vartype env) : string list = List.concat_map (fv_formula env) (env_formulas_to_list env |> List.map snd)

    let is_in_fv_env (env : 'm vartype env) (name : string) : bool = List.mem name (fv_env env)
    let is_in_fv_formula (env : 'm vartype env) (f : 'm vartype F.formula) (name : string) : bool = List.mem name (fv_formula env f)

    let move_variable_to_z_and_up : type m. m vartype env -> m vartype F.formula -> string -> m s vartype env * m s vartype F.formula = fun env f name ->
      match get_variable env name with
      | None -> (up_env env, F.up_formula f)
      | Some (VType nvar) ->
        let pi (VType x : m vartype) : m s vartype F.term = if x = nvar then F.Var (VType (Nat.Z)) else F.Var (VType (Nat.S x)) in
        let (assms, vars) = env in
        let vars : (string * m s vartype) list = (name, VType (Nat.Z)) :: (List.filter (fun (name', _) -> name <> name') vars |> List.map (fun (name, VType x) -> (name, VType (S x)))) in
        ((List.map (fun (name, f) -> (name, F.subst_up pi f)) assms, vars), F.subst_up pi f)

    let move_variable_to_z : type m. m vartype env -> m vartype F.formula -> string -> m vartype env * m vartype F.formula = fun env f name ->
      let (assumptions, vars) = env in
      let rec split_prefix_rev acc = function
        | [] -> None
        | ((n, _) as x) :: xs ->
            if n = name then Some (List.rev acc, x, xs)
            else split_prefix_rev (x :: acc) xs
      in
      let shift_to_zero : type m. m vartype -> m vartype = 
        function
        | VType _ -> VType (Nat.Z)
      in
      match split_prefix_rev [] vars with
      | None -> failwith ("move_variable_to_z: variable '" ^ name ^ "' not found")
      | Some ([], _, _) -> (env, f)
      | Some (prefix, _, suffix) ->
          let new_names =
            name :: (prefix |> List.map fst) @ (suffix |> List.map fst)
          in
          let values = List.map snd vars in
          let values = 
          match values with
          | [] -> []
          | x::xs -> shift_to_zero x :: xs

          in let vars' = List.map2 (fun n v -> (n, v)) new_names values
          in let pi x = F.Var (List.assoc (variable_name env x |> Option.get) vars')
          in let assumptions' = List.map (fun (name, f) -> (name, F.subst pi f)) assumptions
          in let f' = F.subst pi f 
          in ((assumptions', vars'), f')

    let th_assumptions  (th: 'm vartype theorem) : 'm vartype env = let (env, _) = th in env
    let th_consequence (th: 'm vartype theorem) : 'm vartype F.formula = let (_, f) = th in f
    let up_theorem (name : string) (th : 'm vartype theorem) : 'm s vartype theorem =
      let (env, f) = th in
      (add_variable env name, F.up_formula f)
    
    let string_of_th_consequence (th : 'm theorem) : string =
      let env, f = th_assumptions th, th_consequence th in
      F.string_of_formula (fun x -> variable_name env x |> Option.get) f

    let print_env_of_env (env : 'm vartype env) : 'm vartype F.print_env = fun x -> variable_name env x |> Option.get

    let pp_print_theorem (fmtr : Format.formatter) (Th thm : theorem_any) : unit =
      let open Format in
      pp_open_hvbox fmtr 2;
      let env = th_assumptions thm in
      begin match th_assumptions thm |> env_formulas_to_list with
      | [] -> ()
      | (_, f) :: fs ->
        F.pp_print_formula fmtr (fun x -> variable_name env x |> Option.get) f;
        fs |> List.iter (fun (_, f) ->
          pp_print_string fmtr ",";
          pp_print_space fmtr ();
          F.pp_print_formula fmtr (fun x -> variable_name env x |> Option.get) f);
        pp_print_space fmtr ()
      end;
      pp_open_hbox fmtr ();
      pp_print_string fmtr "⊢";
      pp_print_space fmtr ();
      F.pp_print_formula fmtr (fun x -> variable_name env x |> Option.get) (th_consequence thm);
      pp_close_box fmtr ();
      pp_close_box fmtr ()

end

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    open Theorem(L)(F)
    type axiom
    val axiom : 'm vartype env -> axiom -> 'm vartype F.formula
end

module Logic (T : Theory) = struct
    open T
    open Theorem(T.L)(T.F)
  
    type 'm local_thms = (string * 'm theorem) list

    type 'm hole_env = 'm local_thms * 'm env
  
    let empty_hole_env = ([], empty_env)
    let print_env_of_hole_env (env : 'm vartype hole_env) : 'm vartype F.print_env = fun x -> variable_name (snd env) x |> Option.get
    let variable_env_of_hole_env (env : 'm vartype hole_env) : 'm vartype env = snd env

    let variable_hole_env_of_hole_env (env : 'm vartype hole_env) : 'm vartype hole_env = ([], snd env)
      
    let env_of_hole_env (env : 'm vartype hole_env) : 'm vartype env = (List.map (fun (name, th) -> (name, th_consequence th)) (fst env), snd env |> env_variables_to_list)
    let add_assumption_hole (env : 'm vartype hole_env) (name : string) (f : 'm vartype F.formula) : 'm vartype hole_env = 
      let(thms, env) = env in ((name, theorem_refl env f name) :: thms, env)
    let add_theorem_hole (env : 'm vartype hole_env) (name : string) (th : 'm vartype theorem) : 'm vartype hole_env = 
      let(thms, env) = env in ((name, th) :: thms, env)
    let add_variable_hole (env : 'm vartype hole_env) (name : string) : 'm s vartype hole_env = 
      let (thms, env) = env in (List.map (fun (name', th) -> (name', up_theorem name th)) thms, add_variable env name)
    let get_assumption_hole (env : 'm vartype hole_env) (name : string) : 'm vartype theorem option = List.assoc_opt name (fst env)

    let get_variable_hole (env : 'm vartype hole_env) (name : string) : 'm vartype option = get_variable (snd env) name

    let by_assumption_hole (env : 'm vartype hole_env) (name : string) : ('m vartype F.formula * 'm vartype theorem) option = 
      match get_assumption_hole env name with
      | None -> None
      | Some th -> Some (th_consequence th, th)

    let fv_env_hole (env : 'm vartype hole_env) : string list = let env = env_of_hole_env env in fv_env env
    let is_in_fv_env_hole (env : 'm vartype hole_env) (name : string) : bool = List.mem name (fv_env_hole env)
    (* TODO: More efficient *)
    let is_in_fv_formula_hole (env : 'm vartype hole_env) (f : 'm vartype F.formula) (name : string) : bool = List.mem name (fv_formula (env_of_hole_env env) f)
    let move_variable_to_z_hole_and_up (env : 'm vartype hole_env) (f : 'm vartype F.formula) (name : string) : 'm s vartype hole_env * 'm s vartype F.formula =
      let (thms, base_env) = env in
      let thms' =
        thms
        |> List.map (fun (th_name, th) ->
             let (env', f') = move_variable_to_z_and_up (th_assumptions th) (th_consequence th) name in
             (th_name, (env', f')))
      in
      let (base_env', f') = move_variable_to_z_and_up base_env f name in
      ((thms', base_env'), f')
  
    (*type ('a, 'm) proof = ('a, 'm) proof_tactic
    and (_, _) proof_tactic = 
    | Theorem    : 'm vartype theorem -> ('a vartype, 'm vartype) proof_tactic
    | Hole       : 'm vartype hole_env * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_tactic
    | Generalize : string * ('a vartype, 'm s vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | Specialize : ('a vartype, 'm vartype) proof * 'm vartype F.term -> ('a vartype, 'm vartype) proof_tactic
    | ImpI       : ('a vartype, 'm vartype) proof * string -> ('a vartype, 'm vartype) proof_tactic
    | ImpE       : ('a vartype, 'm vartype) proof * ('a vartype, 'm vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | BotE       : ('a vartype, 'm vartype) proof * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_tactic
    | TopI       : ('a vartype, 'm vartype) proof_tactic
    | ConjI      : ('a vartype, 'm vartype) proof * ('a vartype, 'm vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | ConjELeft  : ('a vartype, 'm vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | ConjERight : ('a vartype, 'm vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | DisjILeft  : ('a vartype, 'm vartype) proof * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_tactic
    | DisjIRight : ('a vartype, 'm vartype) proof * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_tactic
    | DisjE      : ('a vartype, 'm vartype) proof * ('a vartype, 'm vartype) proof * ('a vartype, 'm vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    | ExI        : string * ('a vartype, 'm vartype) proof * 'm s vartype F.formula * 'm vartype F.term -> ('a vartype, 'm vartype) proof_tactic
    | ExE        : ('a vartype, 'm vartype) proof * ('a vartype, 'm s vartype) proof -> ('a vartype, 'm vartype) proof_tactic
    and 'a proof_any = Pf : ('a vartype, 'm vartype) proof -> 'a proof_any*)
    type 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    : 'm vartype theorem -> 'm vartype proof_tactic
    | Hole       : 'm vartype hole_env * 'm vartype F.formula -> 'm vartype proof_tactic
    | Generalize : string * 'm s vartype proof -> 'm vartype proof_tactic
    | Specialize : 'm vartype proof * 'm vartype F.term -> 'm vartype proof_tactic
    | ImpI       : 'm vartype proof * string -> 'm vartype proof_tactic
    | ImpE       : 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | BotE       : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | TopI       : 'm vartype proof_tactic
    | ConjI      : 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | ConjELeft  : 'm vartype proof -> 'm vartype proof_tactic
    | ConjERight : 'm vartype proof -> 'm vartype proof_tactic
    | DisjILeft  : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | DisjIRight : 'm vartype proof * 'm vartype F.formula -> 'm vartype proof_tactic
    | DisjE      : 'm vartype proof * 'm vartype proof * 'm vartype proof -> 'm vartype proof_tactic
    | ExI        : string * 'm vartype proof * 'm s vartype F.formula * 'm vartype F.term -> 'm vartype proof_tactic
    | ExE        : 'm vartype proof * 'm s vartype proof -> 'm vartype proof_tactic
    and proof_any = Pf : 'm vartype proof -> proof_any
    
    let pf_tree (t : 'm vartype proof)    : 'm vartype proof_tactic =  t
  
    let new_proof (env : 'm vartype hole_env) (f : 'm vartype F.formula) : 'm vartype proof = Hole(env, f)
  
    let by_assumption (env : 'm vartype env) (name : string) : ('m vartype F.formula * 'm vartype theorem) option = 
      match get_assumption env name with
      | None -> None
      | Some f -> Some (f, (env, f))
  
    let assumption_union (env1 : 'm vartype env) (env2 : 'm vartype env) : 'm vartype env = 
      let (e11, e12), (e21, e22) = env1, env2 in (e11 @ e21, e12 @ (List.fold_left (fun acc x -> List.filter ((<>) x) acc) e22 e12))

    let assumption_subtract (env : 'm vartype env) (f : 'm vartype F.formula) : 'm vartype env = 
      let (e1, e2) = env in (List.filter (fun (_, g) -> f <> g) e1, e2)

    let rec proof_to_theorem : type m. m vartype proof -> m vartype theorem = fun pf ->
      match pf_tree pf with
      | Theorem th -> (th_assumptions th, th_consequence th)
      | Hole _ -> failwith "incomplete proof"
      | Generalize (x, pf) -> let th = proof_to_theorem pf in
        let env, f = th_assumptions th, th_consequence th in
        if is_in_fv_env (env) x 
        then failwith "generalize: variable in fv" 
        else let (env, f) = move_variable_to_z env f x in
        let env = down_env env in (env, Forall(x, f))
      | Specialize (pf, t) -> let th = proof_to_theorem pf in 
        begin match th_consequence th with
        | Forall(_, f) -> (th_assumptions th, F.subst_first_and_down t f)
        | _ -> failwith "specialize"
        end
      | ImpI (pf, name) -> let th = proof_to_theorem pf in let env = th_assumptions th in
        begin match get_assumption env name with
        | None -> failwith "ImpI"
        | Some f -> (assumption_subtract env f, Imp(f, th_consequence th))
        end
      | ImpE (pf1, pf2) -> let th1 = proof_to_theorem pf1 in let th2 = proof_to_theorem pf2 in
        begin match th_consequence th1, th_consequence th2 with
        | Imp(a, b), c when F.alpha_equiv a c -> (assumption_union (th_assumptions th1) (th_assumptions th2), b)
        | _ -> failwith "ImpE"
        end
      | BotE (pf, f) -> let th = proof_to_theorem pf in 
        begin match th_consequence th with
        | Bot -> (th_assumptions th, f)
        | _ -> failwith "BotE"
        end
      | TopI -> thm_top
      | ConjI (pf1, pf2) -> let th1 = proof_to_theorem pf1 in let th2 = proof_to_theorem pf2 in
        (assumption_union (th_assumptions th1) (th_assumptions th2), And(th_consequence th1, th_consequence th2))
      | ConjELeft pf -> let th = proof_to_theorem pf in 
        begin match th_consequence th with
        | And(f, _) -> (th_assumptions th, f)
        | _ -> failwith "ConjELeft"
        end
      | ConjERight pf -> let th = proof_to_theorem pf in 
        begin match th_consequence th with
        | And(_, f) -> (th_assumptions th, f)
        | _ -> failwith "ConjELeft"
        end
      | DisjILeft (pf, f) -> let th = proof_to_theorem pf in
        (th_assumptions th, Or(th_consequence th, f))
      | DisjIRight (pf, f) -> let th = proof_to_theorem pf in
        (th_assumptions th, Or(f, th_consequence th))
      | DisjE (pf1, pf2, pf3) -> let th1 = proof_to_theorem pf1 in let th2 = proof_to_theorem pf2 in let th3 = proof_to_theorem pf3 in
        begin match th_consequence th1 with
        | Or(f, g) -> let env = th_assumptions th1 in
          let res = th_consequence th2 in 
          if res = th_consequence th3 then
            let env = assumption_union env (assumption_subtract (th_assumptions th2) f) in
            let env = assumption_union env (assumption_subtract (th_assumptions th3) g) in
            (env, res)
          else 
            failwith "DisjE: conclusions don't match"
        | _ -> failwith "DisjE"
        end
      | ExI (x, pf, f, t) -> let th = proof_to_theorem pf in let g = th_consequence th in
        if F.subst_first_and_down t f = g then (th_assumptions th, Exists(x, f))
        else failwith "ExI: formulas don't match"
      | ExE (pf1, pf2) -> let th1 = proof_to_theorem pf1 in let th2 = proof_to_theorem pf2 in
        begin match th_consequence th1 with
        | Exists(_, f) -> 
          let th2_env = th_assumptions th2 in
          let x = variable_name th2_env (VType Z) |> Option.get in
          let delta = assumption_subtract (th_assumptions th2) f in
          let g = th_consequence th2 in
          if is_in_fv_env delta x || is_in_fv_formula delta g x 
          then 
            failwith "ExE: Variable is free in the context"
          else
            let delta = down_env delta in
            let g = F.down_formula g in
            (assumption_union (th_assumptions th1) delta, g)
        | _ -> failwith "ExE: Formula not in Exists(...) form"
        end
        
      let axiom_to_theorem env ax : 'm theorem = (env, T.axiom env ax)
  
    let debug_create_theorem (env1 : (string * 'm F.formula) list) (env2 : (string * 'm) list) (f : 'm F.formula) : 'm theorem = ((env1, env2), f)
    let debug_create_env (env1 : (string * 'm F.formula) list) (env2 : (string * 'm) list) = (env1, env2)


  
end

module ProofZipper(T : Theory) = struct
  open Theorem(T.L)(T.F)
  open T
  open Logic(T)

  type (_, _) proof_ctx = 
  | Root          : ('a, 'a) proof_ctx
  | CtxGeneralize : ('a vartype, 'm vartype) proof_ctx * string -> ('a vartype, ('m s) vartype) proof_ctx
  | CtxSpecialize : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.term -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpI       : ('a vartype, 'm vartype) proof_ctx * string -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpELeft   : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxImpERight  : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxBotE       : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjILeft  : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjIRight : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjELeft  : ('a vartype, 'm vartype) proof_ctx -> ('a vartype, 'm vartype) proof_ctx
  | CtxConjERight : ('a vartype, 'm vartype) proof_ctx -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjILeft  : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjIRight : ('a vartype, 'm vartype) proof_ctx * 'm vartype F.formula -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjEFirst : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjESecond : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxDisjEThird : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof * 'm vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxExI        : ('a vartype, 'm vartype) proof_ctx * string * 'm s vartype F.formula * 'm vartype F.term -> ('a vartype, 'm vartype) proof_ctx
  | CtxExELeft    : ('a vartype, 'm vartype) proof_ctx * 'm s vartype proof -> ('a vartype, 'm vartype) proof_ctx
  | CtxExERight   : ('a vartype, 'm vartype) proof_ctx * 'm vartype proof -> ('a vartype, ('m s) vartype) proof_ctx

  and ('a, 'm) proof_zipper = ('a, 'm) proof_ctx * 'm proof
  and 'a proof_zipper_any = Z : ('a vartype, 'm vartype) proof_zipper -> 'a vartype proof_zipper_any

  let get_ctx ((ctx, _) : ('a, 'm vartype) proof_zipper) : ('a, 'm vartype) proof_ctx = ctx
  let get_pf  ((_, pf) : ('a, 'm vartype) proof_zipper) = pf

  let go_up : type a m. (a, m vartype) proof_zipper -> (a proof_zipper_any) option = fun (ctx, pf) ->
    match ctx with
    | Root -> None
    | CtxGeneralize (ctx', x) -> Some (Z (ctx', Generalize (x, pf)))
    | CtxSpecialize (ctx', t) -> Some (Z (ctx', Specialize (pf, t)))
    | CtxImpI (ctx', f) -> Some (Z (ctx', ImpI (pf, f)))
    | CtxImpELeft (ctx', pf') -> Some (Z (ctx', ImpE (pf, pf')))
    | CtxImpERight (ctx', pf') -> Some (Z (ctx', ImpE (pf', pf)))
    | CtxBotE (ctx', f) -> Some (Z (ctx', BotE (pf, f)))
    | CtxConjILeft (ctx', pf') -> Some (Z (ctx', ConjI (pf, pf')))
    | CtxConjIRight (ctx', pf') -> Some (Z (ctx', ConjI (pf', pf)))
    | CtxConjELeft ctx' -> Some (Z (ctx', ConjELeft pf))
    | CtxConjERight ctx' -> Some (Z (ctx', ConjERight pf))
    | CtxDisjILeft (ctx', f) -> Some (Z (ctx', DisjILeft (pf, f)))
    | CtxDisjIRight (ctx', f) -> Some (Z (ctx', DisjIRight (pf, f)))
    | CtxDisjEFirst (ctx', pf2, pf3) -> Some (Z (ctx', DisjE (pf, pf2, pf3)))
    | CtxDisjESecond (ctx', pf1, pf3) -> Some (Z (ctx', DisjE (pf1, pf, pf3)))
    | CtxDisjEThird (ctx', pf1, pf2) -> Some (Z (ctx', DisjE (pf1, pf2, pf)))
    | CtxExI (ctx', x, f, t) -> Some (Z (ctx', ExI (x, pf, f, t)))
    | CtxExELeft (ctx', pf2) -> Some (Z (ctx', ExE (pf, pf2)))
    | CtxExERight (ctx', pf1) -> Some (Z (ctx', ExE (pf1, pf)))

  let rec goto_root : type a m. (a vartype, m vartype) proof_zipper -> a vartype proof_zipper_any = fun z ->
    match go_up z with
    | None -> Z z
    | Some (Z z') -> goto_root z'
    
  let go_down ((ctx, pf) : ('a, 'm vartype) proof_zipper) : 'a proof_zipper_any option =
    match pf_tree pf with
    | Theorem _ | Hole _ | TopI -> None
    | Generalize (x, pf) -> Some (Z (CtxGeneralize (ctx, x), pf))
    | ImpI (pf, f) -> Some (Z (CtxImpI (ctx, f), pf))
    | BotE (pf, f) -> Some (Z (CtxBotE (ctx, f), pf))
    | Specialize (pf, t) -> Some (Z (CtxSpecialize (ctx, t), pf))
    | ConjELeft pf -> Some (Z (CtxConjELeft ctx, pf))
    | ConjERight pf -> Some (Z (CtxConjERight ctx, pf))
    | DisjILeft (pf, f) -> Some (Z (CtxDisjILeft (ctx, f), pf))
    | DisjIRight (pf, f) -> Some (Z (CtxDisjIRight (ctx, f), pf))
    | ExI (x, pf, f, t) -> Some (Z (CtxExI (ctx, x, f, t), pf))
    | ImpE (pf1, pf2) -> Some (Z (CtxImpELeft (ctx, pf2), pf1))
    | ConjI (pf1, pf2) -> Some (Z (CtxConjILeft (ctx, pf2), pf1))
    | DisjE (pf1, pf2, pf3) -> Some (Z (CtxDisjEFirst (ctx, pf2, pf3), pf1))
    | ExE (pf1, pf2) -> Some (Z (CtxExELeft (ctx, pf2), pf1))
    
  let go_left ((ctx, pf) : ('a, 'm vartype) proof_zipper) : 'a proof_zipper_any option =
    match pf_tree pf with
    | ImpE (pf1, pf2) -> Some (Z (CtxImpELeft (ctx, pf2), pf1))
    | ConjI (pf1, pf2) -> Some (Z (CtxConjILeft (ctx, pf2), pf1))
    | DisjE (pf1, pf2, pf3) -> Some (Z (CtxDisjEFirst (ctx, pf2, pf3), pf1))
    | ExE (pf1, pf2) -> Some (Z (CtxExELeft (ctx, pf2), pf1))
    | _ -> None

  let go_right ((ctx, pf) : ('a, 'm vartype) proof_zipper) : 'a proof_zipper_any option =
    match pf_tree pf with
    | ImpE (pf1, pf2) -> Some (Z (CtxImpERight (ctx, pf1), pf2))
    | ConjI (pf1, pf2) -> Some (Z (CtxConjIRight (ctx, pf1), pf2))
    | DisjE (pf1, pf2, pf3) -> Some (Z (CtxDisjESecond (ctx, pf1, pf3), pf2))
    | ExE (pf1, pf2) -> Some (Z (CtxExERight (ctx, pf1), pf2))
    | _ -> None


  let rec next_after : type a m. (a vartype, m vartype) proof_zipper -> a vartype proof_zipper_any option = fun z ->
    let (ctx, pf) = z in
    match ctx with
    | Root -> None
    | CtxImpELeft (ctx', pf_right) -> Some (Z (CtxImpERight (ctx', pf), pf_right))
    | CtxConjILeft (ctx', pf_right) -> Some (Z (CtxConjIRight (ctx', pf), pf_right))
    | CtxDisjEFirst (ctx', pf_second, pf_third) ->
        Some (Z (CtxDisjESecond (ctx', pf, pf_third), pf_second))
    | CtxDisjESecond (ctx', pf_first, pf_third) ->
        Some (Z (CtxDisjEThird (ctx', pf_first, pf), pf_third))
    | CtxExELeft (ctx', pf_right) -> Some (Z (CtxExERight (ctx', pf), pf_right))
    | _ ->
        begin match go_up z with
        | None -> None
        | Some (Z parent) -> next_after parent
        end

  and first_hole : type a m. (a vartype, m vartype) proof_zipper -> a vartype proof_zipper_any option = fun z ->
    match get_pf z with
    | Hole _ -> Some (Z z)
    | _ ->
        begin match go_down z with
        | Some (Z child) -> first_hole child
        | None ->
            begin match next_after z with
            | Some (Z next) -> first_hole next
            | None -> None
            end
        end

  let next_hole ((ctx, pf) : ('a, 'm vartype) proof_zipper) : 'a proof_zipper_any option =
    match next_after (ctx, pf) with
    | None -> None
    | Some (Z z) -> first_hole z
  
  let to_goal (zipper : ('a, 'm vartype) proof_zipper) : 'a proof_zipper_any =
    match first_hole zipper with
    | Some ret -> ret
    | None -> 
      begin match next_hole zipper with
      | Some ret -> ret
      | None -> Z zipper
    end
    
  let goal (zipper : ('a, 'm vartype) proof_zipper) : ('m vartype hole_env * 'm vartype F.formula) option =
    match get_pf zipper with
    | Hole (env, f) -> Some (env, f)
    | _ -> None
    
  let pf_from_root : type a. a vartype proof_zipper_any -> a vartype proof option = fun (Z pf) ->
    match pf with
    | (Root, pf) -> Some pf
    | _ -> None
    
  let qed (zipper : 'a proof_zipper_any) : 'a theorem = let Z zipper = zipper in 
    match pf_from_root (goto_root zipper) with
    | Some pf -> (proof_to_theorem pf)
    | None -> failwith "qed, goto_root failed"

    let pp_print_proof_zipper (fmtr : Format.formatter) (Z pf : 'a proof_zipper_any) : unit =
      match goal pf with
      | None -> Format.pp_print_string fmtr "No more subgoals"
      | Some(env, f) ->
        let env = env_of_hole_env env in
        Format.pp_open_vbox fmtr (-100);
        env |> env_variables_to_list |> List.iter (fun (name, _) ->
          Format.pp_print_cut fmtr ();
          Format.pp_open_hbox fmtr ();
          Format.pp_print_string fmtr name;
          Format.pp_close_box fmtr ());
        Format.pp_print_cut fmtr ();
        Format.pp_open_vbox fmtr (-100);
        env |> env_formulas_to_list |> List.iter (fun (name, f) ->
          Format.pp_print_cut fmtr ();
          Format.pp_open_hbox fmtr ();
          Format.pp_print_string fmtr name;
          Format.pp_print_string fmtr ":";
          Format.pp_print_space fmtr ();
          F.pp_print_formula fmtr (fun x -> variable_name env x |> Option.get) f;
          Format.pp_close_box fmtr ());
        Format.pp_print_cut fmtr ();
        Format.pp_print_string fmtr (String.make 40 '=');
        Format.pp_print_cut fmtr ();
        F.pp_print_formula fmtr (fun x -> variable_name env x |> Option.get) f;
        Format.pp_close_box fmtr ()

end
