open Nat
open Formulas
open Logic

(* TODO: Better error messages *)
module Make (L : Language) (F : module type of Formulas(L)) = struct
  open Theorem(L)(F)

  let ( let* ) r f = match r with Ok x -> f x | Error _ as e -> e

  let format_arities (arities : int list) : string =
    arities |> List.map string_of_int |> String.concat ", "

  let arities_for_name (name : string) (symbols : (string * nat) list) : int list =
    symbols
    |> List.filter_map (fun (n, arity) ->
         if n = name then Some (int_of_nat arity) else None)
    |> List.sort_uniq Int.compare

  let unknown_symbol_message (kind : string) (name : string) : string =
    Printf.sprintf "Unknown %s symbol '%s'" kind name

  let wrong_arity_message (kind : string) (name : string) (got : int) (allowed : int list)
      : string =
    match allowed with
    | [] -> unknown_symbol_message kind name
    | _ ->
        Printf.sprintf "Invalid arity for %s symbol '%s': got %d, expected one of {%s}" kind
          name got (format_arities allowed)

  let rec compile_term : type m. m vartype env -> Formula_ast.term -> (m vartype F.term, string) result =
   fun env term ->
    match term with
    | Formula_ast.Var name -> (
        match get_variable env name with
        | Some v -> Ok (F.Var v)
        | None -> (
            match L.funsym name NZ with
            | Some f -> Ok (F.Fun (f, Nil))
            | None -> Error (unknown_symbol_message "variable or function" name)))
    | Formula_ast.Fun (name, args) ->
        let* args = compile_terms env args in
        let arity = List.length args in
        let NL (n, args) = natlist_of_list args in
        (match L.funsym name n with
        | Some f -> Ok (F.Fun (f, args))
        | None ->
            let allowed = arities_for_name name L.funsym_list in
            Error (wrong_arity_message "function" name arity allowed))

  and compile_terms : type m. m vartype env -> Formula_ast.term list -> (m vartype F.term list, string) result =
   fun env terms ->
    match terms with
    | [] -> Ok []
    | t :: ts ->
        let* t = compile_term env t in
        let* ts = compile_terms env ts in
        Ok (t :: ts)

  let rec compile_formula : type m. m vartype env -> Formula_ast.formula -> (m vartype F.formula, string) result =
   fun env formula ->
    match formula with
    | Formula_ast.Top -> Ok F.Top
    | Formula_ast.Bot -> Ok F.Bot
    | Formula_ast.And (f1, f2) ->
        let* f1 = compile_formula env f1 in
        let* f2 = compile_formula env f2 in
        Ok (F.And (f1, f2))
    | Formula_ast.Or (f1, f2) ->
        let* f1 = compile_formula env f1 in
        let* f2 = compile_formula env f2 in
        Ok (F.Or (f1, f2))
    | Formula_ast.Imp (f1, f2) ->
        let* f1 = compile_formula env f1 in
        let* f2 = compile_formula env f2 in
        Ok (F.Imp (f1, f2))
    | Formula_ast.Forall (name, body) ->
        let env' = add_variable env name in
        let* body = compile_formula env' body in
        Ok (F.Forall (name, body))
    | Formula_ast.Exists (name, body) ->
        let env' = add_variable env name in
        let* body = compile_formula env' body in
        Ok (F.Exists (name, body))
    | Formula_ast.Rel (name, args) ->
        let* args = compile_terms env args in
        let arity = List.length args in
        let NL (n, args) = natlist_of_list args in
        (match L.relsym name n with
        | Some r -> Ok (F.Rel (r, args))
        | None ->
            let allowed = arities_for_name name L.relsym_list in
            Error (wrong_arity_message "relation" name arity allowed))

  let current_position (lexbuf : Lexing.lexbuf) : string =
    let p = lexbuf.lex_curr_p in
    let column = p.pos_cnum - p.pos_bol + 1 in
    Printf.sprintf "line %d, column %d" p.pos_lnum column

  let parse_untyped (input : string) : (Formula_ast.formula, string) result =
    let lexbuf = Lexing.from_string input in
    try Ok (Formula_parser.main Formula_lexer.read lexbuf) with
    | Formula_lexer.SyntaxError msg ->
        Error (Printf.sprintf "%s (%s)" msg (current_position lexbuf))
    | Formula_parser.Error ->
        Error (Printf.sprintf "Syntax error (%s)" (current_position lexbuf))

  let parse_untyped_term (input : string) : (Formula_ast.term, string) result =
    let lexbuf = Lexing.from_string input in
    try Ok (Formula_parser.term_main Formula_lexer.read lexbuf) with
    | Formula_lexer.SyntaxError msg ->
        Error (Printf.sprintf "%s (%s)" msg (current_position lexbuf))
    | Formula_parser.Error ->
        Error (Printf.sprintf "Syntax error (%s)" (current_position lexbuf))

  let parse_formula (input : string) : (F.cformula, string) result =
    let* ast = parse_untyped input in
    compile_formula empty_env ast

  let parse_term (input : string) : (zero vartype F.term, string) result =
    let* ast = parse_untyped_term input in
    compile_term empty_env ast

  let parse_formula_exn (input : string) : F.cformula =
    match parse_formula input with
    | Ok formula -> formula
    | Error msg -> invalid_arg msg

  let parse_term_exn (input : string) : zero vartype F.term =
    match parse_term input with
    | Ok term -> term
    | Error msg -> invalid_arg msg
    
  let parse_formula_env (env : 'm vartype env) (input : string) : ('m vartype F.formula, string) result =
    let* ast = parse_untyped input in compile_formula env ast

  let parse_term_env (env : 'm vartype env) (input : string) : ('m vartype F.term, string) result =
    let* ast = parse_untyped_term input in
    compile_term env ast
    
  let parse_formula_env_exn (env : 'm vartype env) (input : string) : 'm vartype F.formula =
    match parse_formula_env env input with
    | Ok formula -> formula
    | Error msg -> invalid_arg msg

  let parse_term_env_exn (env : 'm vartype env) (input : string) : 'm vartype F.term =
    match parse_term_env env input with
    | Ok term -> term
    | Error msg -> invalid_arg msg
    
end
