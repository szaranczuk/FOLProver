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
    | Var : 'm -> 'm term
    | Fun : ('n nat_s) funsym * ('m term, ('n nat_s)) natlist -> 'm term
    type _ formula =
    | Top | Bot
    | And    : 'm formula * 'm formula -> 'm formula
    | Or     : 'm formula * 'm formula -> 'm formula
    | Imp    : 'm formula * 'm formula -> 'm formula
    | Forall : string * ('m s) formula -> 'm formula
    | Exists : string * ('m s) formula -> 'm formula
    | Rel    : ('n nat_s) relsym * ('m term, ('n nat_s)) natlist -> 'm formula
        
    type cformula = zero formula

    let rec subst : type m. (m s -> m s term) -> m s formula -> m s formula = fun pi f ->
      match f with
      | Top | Bot -> f
      | And (f1, f2) -> And (subst pi f1, subst pi f2)
      | Or (f1, f2) -> Or (subst pi f1, subst pi f2)
      | Imp (f1, f2) -> Imp (subst pi f1, subst pi f2)
      | Forall (x, f) -> Forall(x, subst (extenv pi) f)
      | Exists (x, f) -> Exists(x, subst (extenv pi) f)
      | Rel (r, xs) -> Rel(r, natlist_iter (subst_term pi) xs)

    and subst_term : type m. (m s -> m s term) -> m s term -> m s term = fun pi t ->
      match t with
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term pi) xs)
    and extenv : type m. (m -> m term) -> (m s -> m s term) = fun pi ->
      function
      | Z -> Var Z
      | S x -> up_term (pi x)
    and up_term : type m. m s term -> m s s term = 
      function
      | Var x -> Var (S x)
      | Fun (f, xs) -> Fun(f, natlist_iter up_term xs)

    let rec subst_down : type m. (m s s -> m s term) -> m s s formula -> m s formula = fun pi f ->
      match f with
      | Top -> Top
      | Bot -> Bot
      | And (f1, f2) -> And (subst_down pi f1, subst_down pi f2)
      | Or (f1, f2) -> Or (subst_down pi f1, subst_down pi f2)
      | Imp (f1, f2) -> Imp (subst_down pi f1, subst_down pi f2)
      | Forall (x, f) -> Forall(x, subst_down (extenv_down pi) f)
      | Exists (x, f) -> Exists(x, subst_down (extenv_down pi) f)
      | Rel (r, xs) -> Rel(r, natlist_iter (subst_term_down pi) xs)
    and extenv_down : type m. (m s s -> m s term) -> (m s s s -> m s s term) = fun pi ->
      function
      | Z -> Var Z
      | S x -> up_term (pi x)
    and subst_term_down : type m. (m s s -> m s term) -> m s s term -> m s term = fun pi t ->
      match t with
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term_down pi) xs)
    
    let subst_first_and_down (t : 'm s term) (f : 'm s s formula) : 'm s formula =
      let pi : 'm s s -> 'm s term = fun x ->
        match x with
        | Z -> t
        | S v -> Var v
      in subst_down pi f

    let rec up_formula (f : 'm s formula) : 'm s s formula =
      let rec go : type m. (m s -> m s s term) -> m s formula -> m s s formula = fun pi ->
        function
        | Top -> Top
        | Bot -> Bot
        | And (f1, f2) -> And (go pi f1, go pi f2)
        | Or (f1, f2) -> Or (go pi f1, go pi f2)
        | Imp (f1, f2) -> Imp (go pi f1, go pi f2)
        | Forall (x, f) -> Forall(x, go (extenv_up pi) f)
        | Exists (x, f) -> Exists(x, go (extenv_up pi) f)
        | Rel (r, xs) -> Rel(r, natlist_iter (subst_term_up pi) xs)
      in go (fun x -> Var (S x)) f

    and subst_term_up : type m. (m -> m s term) -> m term -> m s term = fun pi ->
      function
      | Var m -> pi m
      | Fun(f, xs) -> Fun(f, natlist_iter (subst_term_up pi) xs)

    and extenv_up : type m. (m -> m s term) -> (m s -> m s s term) = fun pi ->
      function
      | Z -> Var Z
      | S x -> up_term (pi x)

    let rec natlist_to_list : type a n. (a, n) natlist -> a list =
      function
      | Nil -> []
      | Cons (x, xs) -> x :: natlist_to_list xs

    let rec string_of_term : type m. m term -> string =
      function
      | Var _ -> "x"
      | Fun (f, args) ->
          let args = natlist_to_list args |> List.map string_of_term in
          match args with
          | [] -> string_of_funsym f
          | _ -> Printf.sprintf "%s(%s)" (string_of_funsym f) (String.concat ", " args)

    (* TODO: Lepszy printing (glownie nawiasy) *)
    let rec string_of_formula : type m. m formula -> string =
      function
      | Top -> "⊤"
      | Bot -> "⊥"
      | And (p, q) -> Printf.sprintf "(%s ∧ %s)" (string_of_formula p) (string_of_formula q)
      | Or (p, q) -> Printf.sprintf "(%s ∨ %s)" (string_of_formula p) (string_of_formula q)
      | Imp (p, q) -> Printf.sprintf "(%s → %s)" (string_of_formula p) (string_of_formula q)
      | Forall (s, p) -> Printf.sprintf "∀%s. %s" (s) (string_of_formula p)
      | Exists (s, p) -> Printf.sprintf "∃%s. %s" (s) (string_of_formula p)
      | Rel (r, args) ->
          let args = natlist_to_list args |> List.map string_of_term in
          match args with
          | [] -> string_of_relsym r
          | _ -> Printf.sprintf "%s(%s)" (string_of_relsym r) (String.concat ", " args)

    let pp_print_formula (fmtr : Format.formatter) (f : 'm formula) : unit =
      Format.pp_print_string fmtr (string_of_formula f)
end
