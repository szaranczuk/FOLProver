open Nat

module Symbols : sig
  type 'n funsym 
  type 'n relsym
  type 'n sym =
      | Funsym : 'n funsym -> 'n sym
      | Relsym : 'n relsym -> 'n sym
  val create_funsym : string -> 'n s -> ('n s) funsym
  val create_relsym : string -> 'n s -> ('n s) relsym
  val funsym_arity     : ('n s) funsym -> int
  val relsym_arity     : ('n s) relsym -> int
  val pp_funsym      : ('n s) funsym -> string
  val pp_relsym      : ('n s) relsym -> string
end = struct
  type 'n funsym = { name : string; arity : int }
  type 'n relsym = { name : string; arity : int }
  type 'n sym =
      | Funsym : 'n funsym -> 'n sym
      | Relsym : 'n relsym -> 'n sym
  
  let create_funsym (name : string) (arity : 'n s) : ('n s) funsym = { name = name; arity = int_of_nat (Nat arity) }
  let create_relsym (name : string) (arity : 'n s) : ('n s) relsym = { name = name; arity = int_of_nat (Nat arity) }

  let funsym_arity (s : ('n s funsym)) = s.arity
  let pp_funsym  (s : ('n s funsym)) = s.name
  let relsym_arity (s : ('n s relsym)) = s.arity
  let pp_relsym (s : ('n s relsym)) = s.name
end

module type Language = sig
    open Symbols
    val funsym    : string -> 'n s -> ('n s) funsym option
    val relsym    : string -> 'n s -> ('n s) relsym option
end

module type LanguageScheme = sig
    val funsym : (string * int) list
    val relsym : (string * int) list
end

module MakeLanguage(S : LanguageScheme) : Language = struct
    open Symbols
    let funsym_list = List.map (fun (name, arity) -> (name, nat_of_int arity)) S.funsym
    let relsym_list = List.map (fun (name, arity) -> (name, nat_of_int arity)) S.funsym
    let funsym (type n) (name : string) (arity : n s) : (n s) funsym option =
      match List.find_opt (fun (n, Nat a) -> n = name && Option.is_some (nat_eq a arity)) funsym_list with
      | None -> None
      | Some (n, Nat a) -> 
        begin match nat_eq a arity with 
        | Some Refl -> Some (create_funsym n a)
        | None -> None
      end
    let relsym (type n) (name : string) (arity : n s) : (n s) relsym option =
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
    | Fun : ('n s) funsym * ('m term, ('n s)) natlist -> 'm term
    type _ formula =
    | Top | Bot
    | And    : 'm formula * 'm formula -> 'm formula
    | Or     : 'm formula * 'm formula -> 'm formula
    | Imp    : 'm formula * 'm formula -> 'm formula
    | Forall : string * ('m s) formula -> 'm formula
    | Exists : string * ('m s) formula -> 'm formula
    | Rel    : ('n s) relsym * ('m term, ('n s)) natlist -> 'm formula
        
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
    let rec natlist_to_list : type a n. (a, n) natlist -> a list =
      function
      | Nil _xs -> []
      | Cons (x, xs) -> x :: natlist_to_list xs

    let rec pp_term : type m. m term -> string =
      function
      | Var _ -> "x"
      | Fun (f, args) ->
          let args = natlist_to_list args |> List.map pp_term in
          match args with
          | [] -> pp_funsym f
          | _ -> Printf.sprintf "%s(%s)" (pp_funsym f) (String.concat ", " args)

    let rec pp_formula : type m. m formula -> string =
      function
      | Top -> "⊤"
      | Bot -> "⊥"
      | And (p, q) -> Printf.sprintf "(%s ∧ %s)" (pp_formula p) (pp_formula q)
      | Or (p, q) -> Printf.sprintf "(%s ∨ %s)" (pp_formula p) (pp_formula q)
      | Imp (p, q) -> Printf.sprintf "(%s → %s)" (pp_formula p) (pp_formula q)
      | Forall (s, p) -> Printf.sprintf "∀%s. %s" (s) (pp_formula p)
      | Exists (s, p) -> Printf.sprintf "∃%s. %s" (s) (pp_formula p)
      | Rel (r, args) ->
          let args = natlist_to_list args |> List.map pp_term in
          match args with
          | [] -> pp_relsym r
          | _ -> Printf.sprintf "%s(%s)" (pp_relsym r) (String.concat ", " args)
end