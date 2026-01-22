open Logic
open Nat

module ProverKernel(T : Theory) = struct
  module L = T.L
  module F = T.F
  open Logic(T)
  open ProofZipper(T)
  
  let intro (name : string) (zipper : proof_zipper_any) : proof_zipper_any = let Z zipper = zipper in let res =
  let pf = get_pf zipper in let ctx = get_ctx zipper in
  match pf with
  | Hole (env, Imp(f, g)) -> (CtxImpI ()


end