open Nat

module Symbols = struct
  type 'n funsym = { name : string; arity : int }
  type 'n relsym = { name : string; arity : int }
  type 'n sym =
      | Funsym : 'n funsym -> 'n sym
      | Relsym : 'n relsym -> 'n sym
  
  let create_funsym (name : string) (arity : 'n nat_s) : ('n nat_s) funsym =
    { name = name; arity = int_of_nat (Nat arity) }
  let create_relsym (name : string) (arity : 'n nat_s) : ('n nat_s) relsym =
    { name = name; arity = int_of_nat (Nat arity) }

  let funsym_arity (s : ('n nat_s funsym)) = s.arity
  let string_of_funsym  (s : ('n nat_s funsym)) = s.name
  let relsym_arity (s : ('n nat_s relsym)) = s.arity
  let string_of_relsym (s : ('n nat_s relsym)) = s.name
end

module type Language = sig
    open Symbols
    val funsym_list : (string * nat) list
    val relsym_list : (string * nat) list
    val funsym    : string -> 'n nat_s -> ('n nat_s) funsym option
    val relsym    : string -> 'n nat_s -> ('n nat_s) relsym option
end

module type LanguageScheme = sig
    val funsym : (string * int) list
    val relsym : (string * int) list
end

module MakeLanguage(S : LanguageScheme) : Language = struct
    open Symbols
    let funsym_list = List.map (fun (name, arity) -> (name, nat_of_int arity)) S.funsym
    let relsym_list = List.map (fun (name, arity) -> (name, nat_of_int arity)) S.relsym
    let funsym (type n) (name : string) (arity : n nat_s) : (n nat_s) funsym option =
      match List.find_opt (fun (n, Nat a) -> n = name && Option.is_some (nat_eq a arity)) funsym_list with
      | None -> None
      | Some (n, Nat a) -> 
        begin match nat_eq a arity with 
        | Some Refl -> Some (create_funsym n a)
        | None -> None
      end
    let relsym (type n) (name : string) (arity : n nat_s) : (n nat_s) relsym option =
      match List.find_opt (fun (n, Nat a) -> n = name && Option.is_some (nat_eq a arity)) relsym_list with
      | None -> None
      | Some (n, Nat a) -> 
        begin match nat_eq a arity with 
        | Some Refl -> Some (create_relsym n a)
        | None -> None
      end
end

(* n - arności symboli, m - liczba zmiennych związanych *)
module Formulas (L : Language) = struct
  open Symbols
    type _ term =
    | Var : 'm vartype -> 'm vartype term
    | Fun : ('n nat_s) funsym * ('m vartype term, ('n nat_s)) natlist -> 'm vartype term
    type _ formula =
    | Top | Bot
    | And    : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Or     : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Imp    : 'm vartype formula * 'm vartype formula -> 'm vartype formula
    | Forall : string * ('m s) vartype formula -> 'm vartype formula
    | Exists : string * ('m s) vartype formula -> 'm vartype formula
    | Rel    : ('n nat_s) relsym * ('m vartype term, ('n nat_s)) natlist -> 'm vartype formula
        
    type cformula = zero vartype formula
  
    let rec subst : type m. (m vartype -> m vartype term) -> m vartype formula -> m vartype formula = fun pi f ->
      match f with
      | Top | Bot -> f
      | And (f1, f2) -> And (subst pi f1, subst pi f2)
      | Or (f1, f2) -> Or (subst pi f1, subst pi f2)
      | Imp (f1, f2) -> Imp (subst pi f1, subst pi f2)
      | Forall (x, f) -> Forall(x, subst (extenv pi) f)
      | Exists (x, f) -> Exists(x, subst (extenv pi) f)
      | Rel (r, xs) -> Rel(r, natlist_iter (subst_term pi) xs)

    and subst_term : type m. (m vartype -> m vartype term) -> m vartype term -> m vartype term = fun pi t ->
      match t with
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term pi) xs)
    and extenv : type m. (m vartype -> m vartype term) -> (m s vartype -> m s vartype term) = fun pi ->
      function
      | VType Z -> Var (VType Z)
      | VType (S x) -> up_term (pi (VType x))
    and up_term : type m. m vartype term -> m s vartype term = 
      function
      | (Var VType x) -> Var (VType (S x))
      | Fun (f, xs) -> Fun(f, natlist_iter up_term xs)

    let rec subst_down : type m. (m s vartype -> m vartype term) -> m s vartype formula -> m vartype formula = fun pi f ->
      match f with
      | Top -> Top
      | Bot -> Bot
      | And (f1, f2) -> And (subst_down pi f1, subst_down pi f2)
      | Or (f1, f2) -> Or (subst_down pi f1, subst_down pi f2)
      | Imp (f1, f2) -> Imp (subst_down pi f1, subst_down pi f2)
      | Forall (x, f) -> Forall(x, subst_down (extenv_down pi) f)
      | Exists (x, f) -> Exists(x, subst_down (extenv_down pi) f)
      | Rel (r, xs) -> Rel(r, natlist_iter (subst_term_down pi) xs)
    and extenv_down : type m. (m s vartype -> m vartype term) -> (m s s vartype -> m s vartype term) = fun pi ->
      function
      | VType Z -> Var (VType Z)
      | VType (S x) -> up_term (pi (VType x))
    and subst_term_down : type m. (m s vartype -> m vartype term) -> m s vartype term -> m vartype term = fun pi t ->
      match t with
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term_down pi) xs)
    
    let subst_first_and_down : type m. m vartype term -> m s vartype formula -> m vartype formula = fun t f ->
      let pi : m s vartype -> m vartype term = fun x ->
        match x with
        | VType Z -> t
        | VType (S v) -> Var (VType v)
      in subst_down pi f

    let subst_first : type m. m vartype term -> m vartype formula -> m vartype formula = fun t f ->
      let pi : m vartype -> m vartype term = fun x ->
        match x with
        | VType Z -> t
        | v -> Var v
      in subst pi f
    
    let rec subst_up : type m. (m vartype -> m s vartype term) -> m vartype formula -> m s vartype formula = fun pi ->
        function
        | Top -> Top
        | Bot -> Bot
        | And (f1, f2) -> And (subst_up pi f1, subst_up pi f2)
        | Or (f1, f2) -> Or (subst_up pi f1, subst_up pi f2)
        | Imp (f1, f2) -> Imp (subst_up pi f1, subst_up pi f2)
        | Forall (x, f) -> Forall(x, subst_up (extenv_up pi) f)
        | Exists (x, f) -> Exists(x, subst_up (extenv_up pi) f)
        | Rel (r, xs) -> Rel(r, natlist_iter (subst_term_up pi) xs)
    and subst_term_up : type m. (m vartype -> m s vartype term) -> m vartype term -> m s vartype term = fun pi ->
      function
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term_up pi) xs)
    and extenv_up : type m. (m vartype -> m s vartype term) -> (m s vartype -> m s s vartype term) = fun pi ->
      function
      | VType Z -> Var (VType Z)
      | VType (S x) -> up_term (pi (VType x))

    let up_formula : type m. m vartype formula -> m s vartype formula = fun f ->
      subst_up (fun (x : m vartype) -> 
        match x with
        | VType x -> Var (VType (S x))) f



    let down_formula : type m. m s vartype formula -> m vartype formula = fun f ->
      let pi : m s vartype -> m vartype term = fun x ->
        match x with
        | VType Z -> failwith "formula down: free variable occurs"
        | VType (S v) -> Var (VType v)
      in subst_down pi f

    let rec eq_nat_s : type a b. a s -> b s -> bool = fun x y ->
      match x, y with
      | Z, Z -> true
      | S x, S y -> eq_nat_s x y
      | _ -> false

    let eq_var : type a b. a vartype -> b vartype -> bool = fun (VType x) (VType y) ->
      eq_nat_s x y

    let eq_funsym : type a b. a nat_s funsym -> b nat_s funsym -> bool = fun f1 f2 ->
      string_of_funsym f1 = string_of_funsym f2 && funsym_arity f1 = funsym_arity f2

    let eq_relsym : type a b. a nat_s relsym -> b nat_s relsym -> bool = fun r1 r2 ->
      string_of_relsym r1 = string_of_relsym r2 && relsym_arity r1 = relsym_arity r2

    let rec alpha_equiv_terms : type m a b. (m vartype term, a) natlist -> (m vartype term, b) natlist -> bool =
      fun xs ys ->
      match xs, ys with
      | Nil, Nil -> true
      | Cons (x, xs), Cons (y, ys) -> alpha_equiv_term x y && alpha_equiv_terms xs ys
      | _, _ -> false

    and alpha_equiv_term : type m. m vartype term -> m vartype term -> bool = fun t1 t2 ->
      match t1, t2 with
      | Var x, Var y -> eq_var x y
      | Fun (f1, xs1), Fun (f2, xs2) -> eq_funsym f1 f2 && alpha_equiv_terms xs1 xs2
      | _ -> false

    and alpha_equiv : type m. m vartype formula -> m vartype formula -> bool = fun f1 f2 ->
      match f1, f2 with
      | Top, Top | Bot, Bot -> true
      | And (a1, b1), And (a2, b2)
      | Or (a1, b1), Or (a2, b2)
      | Imp (a1, b1), Imp (a2, b2) ->
          alpha_equiv a1 a2 && alpha_equiv b1 b2
      | Forall (_, g1), Forall (_, g2)
      | Exists (_, g1), Exists (_, g2) ->
          alpha_equiv g1 g2
      | Rel (r1, xs1), Rel (r2, xs2) ->
          eq_relsym r1 r2 && alpha_equiv_terms xs1 xs2
      | _ -> false
    
    type 'm print_env = 'm -> string
  
    let print_env_add : type m. m vartype print_env -> string -> m s vartype print_env = fun env s ->
      function
      | VType Z -> s
      | VType (S x) -> env (VType x)

    let rec string_of_term : type m. m print_env -> m term -> string = fun env ->
      function
      | Var x -> env x
      | Fun (f, args) ->
          let args = natlist_to_list args |> List.map (string_of_term env) in
          match args with
          | [] -> string_of_funsym f
          | _ -> Printf.sprintf "%s(%s)" (string_of_funsym f) (String.concat ", " args)

    (* TODO: Lepszy printing (glownie nawiasy) *)
    let rec string_of_formula : type m. m vartype print_env -> m vartype formula -> string = fun env ->
      function
      | Top -> "⊤"
      | Bot -> "⊥"
      | And (p, q) -> Printf.sprintf "(%s ∧ %s)" (string_of_formula env p) (string_of_formula env q)
      | Or (p, q) -> Printf.sprintf "(%s ∨ %s)" (string_of_formula env p) (string_of_formula env q)
      | Imp (p, q) -> Printf.sprintf "(%s → %s)" (string_of_formula env p) (string_of_formula env q)
      | Forall (s, p) -> let env = print_env_add env s in Printf.sprintf "∀%s. %s" (s) (string_of_formula env p)
      | Exists (s, p) -> let env = print_env_add env s in Printf.sprintf "∃%s. %s" (s) (string_of_formula env p)
      | Rel (r, args) ->
          let args = natlist_to_list args |> List.map (string_of_term env) in
          match args with
          | [] -> string_of_relsym r
          | _ -> Printf.sprintf "%s(%s)" (string_of_relsym r) (String.concat ", " args)

    let db_index_of_var : type m. m vartype -> int =
      let rec go : type a. a s -> int = function
        | Z -> 0
        | S x -> 1 + go x
      in
      function
      | VType x -> go x

    let rec string_of_term_raw : type m. m vartype term -> string = function
      | Var x -> Printf.sprintf "Var(%d)" (db_index_of_var x)
      | Fun (f, args) ->
          let args =
            args |> natlist_to_list |> List.map string_of_term_raw |> String.concat "; "
          in
          Printf.sprintf "Fun(%s,[%s])" (string_of_funsym f) args

    let rec string_of_formula_raw : type m. m vartype formula -> string = function
      | Top -> "Top"
      | Bot -> "Bot"
      | And (p, q) ->
          Printf.sprintf "And(%s,%s)" (string_of_formula_raw p) (string_of_formula_raw q)
      | Or (p, q) ->
          Printf.sprintf "Or(%s,%s)" (string_of_formula_raw p) (string_of_formula_raw q)
      | Imp (p, q) ->
          Printf.sprintf "Imp(%s,%s)" (string_of_formula_raw p) (string_of_formula_raw q)
      | Forall (x, p) ->
          Printf.sprintf "Forall(%s,%s)" x (string_of_formula_raw p)
      | Exists (x, p) ->
          Printf.sprintf "Exists(%s,%s)" x (string_of_formula_raw p)
      | Rel (r, args) ->
          let args =
            args |> natlist_to_list |> List.map string_of_term_raw |> String.concat "; "
          in
          Printf.sprintf "Rel(%s,[%s])" (string_of_relsym r) args

    let string_of_cformula (f : cformula) = string_of_formula (fun _ -> failwith "") f
    let pp_print_cformula (fmtr : Format.formatter) (f : cformula) : unit =
      Format.pp_print_string fmtr (string_of_cformula f)

    let pp_print_formula : type m. Format.formatter -> m vartype print_env -> m vartype formula -> unit = fun fmtr env f ->
      Format.pp_print_string fmtr (string_of_formula env f)
end
