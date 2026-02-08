open Logic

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
    | Some (env, (Imp(f, g))) -> Z (CtxImpI (ctx, name), new_proof (add_assumption env name f) g)
    | Some (env, (Forall(x, f))) -> Z (CtxGeneralize (ctx, x), new_proof (add_variable env name) f)
    | _ -> failwith "intro"
    
  let rec aux_apply (env : 'm env) (phi : 'm F.formula) (f : 'm F.formula) (f_pf : 'm proof) ((ctx, pf) : 'm proof_zipper) =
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
    

(* TODO: next_hole prawdopodobnie lekko zjebany *)

let apply f pf =
    let (ass, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply"
    in aux_apply ass phi f (new_proof ass f) pf |> to_goal

let apply_assm (name : string) ((Z pf) : proof_zipper_any) : proof_zipper_any =
    let (env, phi) = 
        match goal pf with
        | Some g -> g
        | None -> failwith "apply"
    in match by_assumption env name with
    | Some (f, th) -> aux_apply env phi f (Theorem th) pf |> to_goal
    | None -> failwith "apply_assm invalid name"

end