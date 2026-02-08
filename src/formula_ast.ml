type term =
  | Var of string
  | Fun of string * term list

type formula =
  | Top
  | Bot
  | And of formula * formula
  | Or of formula * formula
  | Imp of formula * formula
  | Forall of string * formula
  | Exists of string * formula
  | Rel of string * term list
  
  let rec string_of_untyped_term : term -> string =
  function 
  | Var x -> x
  | Fun (f, xs) -> Printf.sprintf "%s(%s)" (f) (String.concat ", " (List.map string_of_untyped_term xs))


  let rec string_of_untyped_formula : formula -> string = 
    function
    | Top -> "⊤"
    | Bot -> "⊥"
    | And (p, q) -> Printf.sprintf "(%s ∧ %s)" (string_of_untyped_formula p) (string_of_untyped_formula q)
    | Or (p, q) -> Printf.sprintf "(%s ∨ %s)" (string_of_untyped_formula p) (string_of_untyped_formula q)
    | Imp (p, q) -> Printf.sprintf "(%s → %s)" (string_of_untyped_formula p) (string_of_untyped_formula q)
    | Forall (s, p) -> Printf.sprintf "∀%s. %s" (s) (string_of_untyped_formula p)
    | Exists (s, p) -> Printf.sprintf "∃%s. %s" (s) (string_of_untyped_formula p)
    | Rel (r, args) ->
        begin match List.map string_of_untyped_term args with
        | [] -> r
        | xs -> Printf.sprintf "%s(%s)" (r) (String.concat ", " xs)
        end