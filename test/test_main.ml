open Fol_prover
open Nat
open Logic

module TestLanguageScheme : Formulas.LanguageScheme = struct
  let funsym = [ ("0", 0); ("s", 1); ("+", 2) ]
  let relsym = [ ("=", 2); ("P", 1) ]
end

module L = Formulas.MakeLanguage (TestLanguageScheme)

module F = Formulas.Formulas (L)
module P = Parse_formulas.Make (L) (F)

module TestTheory : Theory = struct
  module L = L
  module F = F
  type axiom = unit
  let axiom _ _ = F.Top
end

module PTT = Parse_formulas.Make (TestTheory.L) (TestTheory.F)


module PAPI = Proverapi.ProverAPI(TestTheory)

let test_parses_closed_formula () =
  let input = "forall x. exists y. =(x, +(y, 0)) -> P(y)" in
  match P.parse_formula input with
  | Ok _ -> ()
  | Error msg -> Alcotest.failf "Expected successful parse, got error: %s" msg

let test_rejects_bad_relation_arity () =
  let input = "=(0)" in
  match P.parse_formula input with
  | Ok _ -> Alcotest.fail "Expected arity error"
  | Error _ -> ()

let test_rejects_unknown_relation () =
  let input = "Q(0)" in
  match P.parse_formula input with
  | Ok _ -> Alcotest.fail "Expected unknown symbol error"
  | Error _ -> ()
  
let parser_test_soundness_1 () =
  let input = "∃x.∀y. =(y, x)" in
  let expected_output = let open F in 
  Exists("x", Forall("y", Rel(L.relsym "=" (NS (NS NZ)) |> Option.get, Cons(Var (VType Z), Cons (Var (VType (S Z)), Nil))))) in
  match P.parse_formula input with
  | Ok f -> if f = expected_output then () else 
    begin match P.parse_untyped input with
    | Ok f -> Alcotest.failf "Expected %s, recieved %s" (F.string_of_cformula expected_output) (Formula_ast.string_of_untyped_formula f)
    | Error _ -> Alcotest.fail "Dupa"
  end
  | Error str -> Alcotest.failf "Parser failed to parse (%s)" str

let parser_test_soundness_2 () =
  let input = "∃var. ∀test. =(+(var, test), 0)" in
  let expected_output = input in
  match P.parse_formula input with
  | Ok f -> let sf = F.string_of_cformula f in 
    if sf = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output sf
  | Error str -> Alcotest.failf "Parser failed to parse (%s)" str
let parser_test_soundness_3 () =
  let open PAPI in
  let open Theorem(TestTheory.L)(TestTheory.F) in
  let open Logic(TestTheory) in
  let open PAPI.PZ in
  let input = proof ["x"; "y"] [("h1", "=(y, y)")] "∀x. =(y, y)" in
  let expected_output = "Rel(=,[Var(0); Var(0)])" in
  let IP (Z zip) = input in let (env, _) = goal zip |> Option.get in let th = get_assumption_hole env "h1" |> Option.get in
  let out = TestTheory.F.string_of_formula_raw (th_consequence th) in
  if out = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output out

let move_to_z_test_1 () =
  let open Theorem(TestTheory.L)(TestTheory.F) in
  let open Logic(TestTheory) in
  let env = debug_create_env [] ["x", VType Nat.Z; "y", VType (Nat.S (Nat.Z))] in
  let input = PTT.parse_formula_env_exn env "=(x, y)" in
  let expected_output = "Rel(=,[Var(1); Var(0)])" in
  let (_, f) = move_variable_to_z env input "y" in
  let out = TestTheory.F.string_of_formula_raw f in
  if out = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output out

let move_to_z_test_2 () =
  let open Theorem(TestTheory.L)(TestTheory.F) in
  let open Logic(TestTheory) in
  let env = debug_create_env [] ["x", VType Nat.Z; "y", VType (Nat.S (Nat.Z))] in
  let input = PTT.parse_formula_env_exn env "=(x, y)" in
  let expected_output = "Rel(=,[Var(0); Var(1)])" in
  let out = TestTheory.F.string_of_formula_raw input in
  if out = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output out
let move_to_z_test_3 () =
  let open Theorem(TestTheory.L)(TestTheory.F) in
  let open Logic(TestTheory) in
  let env = debug_create_env [] ["x", VType Nat.Z; "y", VType (Nat.S (Nat.Z))] in
  let input = PTT.parse_formula_env_exn env "=(x, y)" in
  let expected_output = "Rel(=,[Var(1); Var(0)])" in
  let (_, f) = move_variable_to_z_and_up env input "y" in
  let out = TestTheory.F.string_of_formula_raw f in
  if out = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output out

let generalize_test_1 () =
  let open PAPI in
  let open Theorem(TestTheory.L)(TestTheory.F) in
  let input = proof ["x"; "y"] [("h1", "=(y, y)")] "∀x. =(y, y)" in
  let expected_output = "∀x. =(y, y)" in
  let Th th = let IP (Z zip) = input in Th (PAPI.Kernel.generalize_assm "h1" "x" zip |> PAPI.PZ.qed) in
  let out = string_of_th_consequence th in
  if out = expected_output then () else Alcotest.failf "Expected %s, recieved %s" expected_output out


let () =
  let open Alcotest in
  run "fol_prover"
    [
      ( "parser",
        [
          test_case "parses closed formula" `Quick test_parses_closed_formula;
          test_case "rejects bad relation arity" `Quick test_rejects_bad_relation_arity;
          test_case "rejects unknown relation" `Quick test_rejects_unknown_relation;
          test_case "soudness test 1" `Quick parser_test_soundness_1;
          test_case "soudness test 2" `Quick parser_test_soundness_2;
          test_case "soudness test 3" `Quick parser_test_soundness_3;
        ] );
      ( "move_to_z",
        [
          test_case "move_to_z 1" `Quick move_to_z_test_1;
          test_case "move_to_z 2" `Quick move_to_z_test_2;
          test_case "move_to_z 3" `Quick move_to_z_test_3;
        ] );
      ( "generalize",
        [
          test_case "generalize 1" `Quick generalize_test_1;
        ] );
    ]
