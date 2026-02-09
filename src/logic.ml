(* In this code 'n s are like members of nat. We use GADT to validate formulas correctness *)
open Nat
open Formulas

module type Theory = sig
    module L : Language
    module F : module type of Formulas(L)
    type axiom
    val axiom : axiom -> F.cformula
end

module Theorem (L : Language) (F : module type of Formulas(L)) = struct

    (* TODO: Efficient environment *)
    type 'm env = (string * 'm F.formula) list * (string * 'm) list
    and env_any = Z : 'm env -> env_any
  
    type 'm theorem = 'm env * 'm F.formula
    type theorem_any = Th : 'm theorem -> theorem_any
  
    let empty_env : 'm env = ([], [])
    let thm_top   : 'm theorem = (empty_env, Top)

    (* TODO: Name collisions *)
    let add_assumption (env : 'm env) (name : string) (f : 'm F.formula) : 'm env =
      let (xs, ys) = env in ((name, f)::xs, ys)

    let add_variable (env : 'm env) (name : string) : 'm s env = 
      let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.up_formula f)) xs, (name, Z)::(List.map (fun (name, v) -> (name, S v)) ys))
    


    let env_formulas_to_list (env : 'm env) : (string * 'm F.formula) list = fst env
    let env_variables_to_list (env : 'm env) : (string * 'm) list = snd env

    let up_env (env : 'm env) : 'm s env = 
      let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.up_formula f)) xs, (List.map (fun (name, v) -> (name, S v)) ys))

    let down_env (env : 'm s env) : 'm env = 
      let pi (x : 'm s) = 
        match x with
        | Z -> failwith "free variable occurs"
        | S x -> x
      in let (xs, ys) = env in (List.map (fun (name, f) -> (name, F.down_formula f)) xs, (List.map (fun (name, v) -> (name, pi v)) ys))
    
    let get_assumption (env : 'm env) (name : string) : 'm F.formula option = List.assoc_opt name (fst env)
    let get_variable (env : 'm env) (name : string) : 'm option = List.assoc_opt name (snd env)

    let variable_name (env : 'm env) (variable : 'm) : string option = List.assoc_opt variable (List.map Pair.swap (snd env))
  
    let fv_formula (env : 'm env) (f : 'm F.formula) : string list =
      let rec fv_term : type m. m env -> m F.term -> string list = fun env t ->
        match t with
        | Var x -> 
          begin match variable_name env x with
          | Some name -> [name]
          | None -> []
        end
        | Fun (_, xs) -> natlist_concat_map (fv_term env) xs
      in
      let rec go : type m. m env -> m F.formula -> string list = fun env f ->
        match f with
        | Top | Bot -> []
        | And (f1, f2) | Or (f1, f2) | Imp(f1, f2) -> (go env f1) @ (go env f2)
        | Forall (_, f) | Exists (_, f) -> go (up_env env) f
        | Rel (_, xs) -> natlist_concat_map (fv_term env) xs
    in go env f

    let fv_env (env : 'm env) : string list = List.concat_map (fv_formula env) (env_formulas_to_list env |> List.map snd)

    let is_in_fv_env (env : 'm env) (name : string) : bool = List.mem name (fv_env env)
    let is_in_fv_formula (env : 'm env) (f : 'm F.formula) (name : string) : bool = List.mem name (fv_formula env f)

    let move_variable_to_z (env : 'm s env) (f : 'm s F.formula) (name : string) : 'm s env * 'm s F.formula =
      let (assumptions, vars) = env in
      let rec split_prefix_rev acc = function
        | [] -> None
        | ((n, _) as x) :: xs ->
            if String.equal n name then Some (List.rev acc, x, xs)
            else split_prefix_rev (x :: acc) xs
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
          | _::xs -> (Nat.Z : 'm s) :: xs
          in let vars' = List.map2 (fun n v -> (n, v)) new_names values
          in let pi x = F.Var (List.assoc (variable_name env x |> Option.get) vars')
          in let assumptions' = List.map (fun (name, f) -> (name, F.subst pi f)) assumptions
          in let f' = F.subst pi f 
          in ((assumptions', vars'), f')

    let th_assumptions  (th: 'm theorem) : 'm env = let (env, _) = th in env
    let th_consequence (th: 'm theorem) : 'm F.formula = let (_, f) = th in f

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

module Logic (T : Theory) = struct
    module L = T.L
    module F = T.F
    open Theorem(T.L)(T.F)
  
    type 'm proof = 'm proof_tactic
    and _ proof_tactic = 
    | Theorem    : 'm theorem -> 'm proof_tactic
    | Hole       : 'm env * 'm F.formula -> 'm proof_tactic
    | Generalize : string * 'm s proof -> 'm proof_tactic
    | Specialize : 'm proof * 'm F.term -> 'm proof_tactic
    | ImpI       : 'm proof * string -> 'm proof_tactic
    | ImpE       : 'm proof * 'm proof -> 'm proof_tactic
    | BotE       : 'm proof * 'm F.formula -> 'm proof_tactic
    | TopI       : 'm proof_tactic
    | ConjI      : 'm proof * 'm proof -> 'm proof_tactic
    | ConjELeft  : 'm proof -> 'm proof_tactic
    | ConjERight : 'm proof -> 'm proof_tactic
    | DisjILeft  : 'm proof * 'm F.formula -> 'm proof_tactic
    | DisjIRight : 'm proof * 'm F.formula -> 'm proof_tactic
    | DisjE      : 'm proof * 'm proof * 'm proof -> 'm proof_tactic
    | ExI        : string * 'm proof * 'm s F.formula * 'm F.term -> 'm proof_tactic
    | ExE        : 'm proof * 'm s proof -> 'm proof_tactic
    and proof_any = Pf : 'm proof -> proof_any
    
    let pf_tree (t : 'm proof)    : 'm proof_tactic =  t
  
    let new_proof (env : 'm env) (f : 'm F.formula) : 'm proof = Hole(env, f)
  
    let by_assumption (env : 'm env) (name : string) : ('m F.formula * 'm theorem) option = 
      match get_assumption env name with
      | None -> None
      | Some f -> Some (f, (env, f))
  
    let assumption_union (env1 : 'm env) (env2 : 'm env) : 'm env = 
      let (e11, e12), (e21, e22) = env1, env2 in (e11 @ e21, e12 @ e22)

    let assumption_subtract (env : 'm env) (f : 'm F.formula) : 'm env = 
      let (e1, e2) = env in (List.filter (fun (_, g) -> g <> f) e1, e2)
    
    
    let rec proof_to_theorem : type m. m proof -> m theorem = fun pf ->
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
        | Some f -> (env, Imp(f, th_consequence th))
        end
      | ImpE (pf1, pf2) -> let th1 = proof_to_theorem pf1 in let th2 = proof_to_theorem pf2 in
        begin match th_consequence th1, th_consequence th2 with
        | Imp(a, b), c when a = c -> (assumption_union (th_assumptions th1) (th_assumptions th2), b)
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
          let x = variable_name th2_env Z |> Option.get in
          let delta = assumption_subtract (th_assumptions th2) f in
          let g = th_consequence th2 in
          if is_in_fv_env delta x || is_in_fv_formula delta g x 
          then 
            failwith "ExE: Variable is free in the context"
          else
            (down_env delta, F.down_formula g)
        | _ -> failwith "ExE: Formula not in Exists(...) form"
        end
        
      let axiom_to_theorem (ax : T.axiom) : zero theorem = (empty_env, T.axiom ax)
  
    let debug_create_theorem (env1 : (string * 'm F.formula) list) (env2 : (string * 'm) list) (f : 'm F.formula) : 'm theorem = ((env1, env2), f)
    let debug_create_env (env1 : (string * 'm F.formula) list) (env2 : (string * 'm) list) = (env1, env2)


  
end

module ProofZipper(T : Theory) = struct
  module PLogic = Logic(T)
  module L = T.L
  module F = T.F
  open PLogic
  open Theorem(T.L)(T.F)

  type _ proof_ctx = 
  | Root
  | CtxGeneralize : 'm proof_ctx * string -> ('m s) proof_ctx
  | CtxSpecialize : 'm proof_ctx * 'm F.term -> 'm proof_ctx
  | CtxImpI       : 'm proof_ctx * string -> 'm proof_ctx
  | CtxImpELeft   : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxImpERight  : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxBotE       : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxConjILeft  : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxConjIRight : 'm proof_ctx * 'm proof -> 'm proof_ctx
  | CtxConjELeft  : 'm proof_ctx -> 'm proof_ctx
  | CtxConjERight : 'm proof_ctx -> 'm proof_ctx
  | CtxDisjILeft  : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxDisjIRight : 'm proof_ctx * 'm F.formula -> 'm proof_ctx
  | CtxDisjEFirst : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxDisjESecond : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxDisjEThird : 'm proof_ctx * 'm proof * 'm proof -> 'm proof_ctx
  | CtxExI        : 'm proof_ctx * string * 'm s F.formula * 'm F.term -> 'm proof_ctx
  | CtxExELeft    : 'm proof_ctx * 'm s proof -> 'm proof_ctx
  | CtxExERight   : 'm proof_ctx * 'm proof -> ('m s) proof_ctx

  and 'm proof_zipper = 'm proof_ctx * 'm proof
  and proof_zipper_any = Z : 'm proof_zipper -> proof_zipper_any

  let get_ctx ((ctx, _) : 'm proof_zipper) : 'm proof_ctx = ctx
  let get_pf  ((_, pf) : 'm proof_zipper) : 'm proof = pf

  let go_up : type m. m proof_zipper -> proof_zipper_any option = fun (ctx, pf) ->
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

  let rec goto_root : type m. m proof_zipper -> proof_zipper_any = fun z ->
    match go_up z with
    | None -> Z z
    | Some (Z z') -> goto_root z'
    
  let go_down ((ctx, pf) : 'm proof_zipper) : proof_zipper_any option =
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
    
  let go_left ((ctx, pf) : 'm proof_zipper) : proof_zipper_any option =
    match pf_tree pf with
    | ImpE (pf1, pf2) -> Some (Z (CtxImpELeft (ctx, pf2), pf1))
    | ConjI (pf1, pf2) -> Some (Z (CtxConjILeft (ctx, pf2), pf1))
    | DisjE (pf1, pf2, pf3) -> Some (Z (CtxDisjEFirst (ctx, pf2, pf3), pf1))
    | ExE (pf1, pf2) -> Some (Z (CtxExELeft (ctx, pf2), pf1))
    | _ -> None

  let go_right ((ctx, pf) : 'm proof_zipper) : proof_zipper_any option =
    match pf_tree pf with
    | ImpE (pf1, pf2) -> Some (Z (CtxImpERight (ctx, pf1), pf2))
    | ConjI (pf1, pf2) -> Some (Z (CtxConjIRight (ctx, pf1), pf2))
    | DisjE (pf1, pf2, pf3) -> Some (Z (CtxDisjESecond (ctx, pf1, pf3), pf2))
    | ExE (pf1, pf2) -> Some (Z (CtxExERight (ctx, pf1), pf2))
    | _ -> None


  let rec next_after : type m. m proof_zipper -> proof_zipper_any option = fun z ->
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

  and first_hole : type m. m proof_zipper -> proof_zipper_any option = fun z ->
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

  let next_hole ((ctx, pf) : 'm proof_zipper) : proof_zipper_any option =
    match next_after (ctx, pf) with
    | None -> None
    | Some (Z z) -> first_hole z
  
  let to_goal (zipper : 'm proof_zipper) : proof_zipper_any =
    match first_hole zipper with
    | Some ret -> ret
    | None -> Z zipper
    
  let goal (zipper : 'm proof_zipper) : ('m env * 'm F.formula) option =
    match get_pf zipper with
    | Hole (env, f) -> Some (env, f)
    | _ -> None
    
  let qed (zipper : proof_zipper_any) : theorem_any = let Z zipper = zipper in 
    match goto_root zipper with
    | Z (Root, pf) -> Th (proof_to_theorem pf)
    | _ -> failwith "qed, goto_root failed"

    let pp_print_proof_zipper (fmtr : Format.formatter) (Z pf : proof_zipper_any) : unit =
      match goal pf with
      | None -> Format.pp_print_string fmtr "No more subgoals"
      | Some(env, f) ->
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
