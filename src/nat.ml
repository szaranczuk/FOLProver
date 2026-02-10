(* TODO: Modul na natlist *)

type zero = |

(* Z (S Z) (S (S Z)) \in zero s s*)
type _ s =
  | Z : 'a s
  | S : 'a s -> 'a s s
  
type _ vartype =
  | VType : 'a s -> 'a s vartype

let lift_vartype : type m. m vartype -> m s vartype = fun v -> 
  match v with
  | VType v -> VType (S v)

let lower_vartype : type m. m s vartype -> m vartype = fun v -> 
  match v with
  | VType Z -> failwith "lower_vartype: cannot lower Z"
  | VType (S x) -> VType x

(* NS (NS Z)* \in zero nat_s nat_s *)
type _ nat_s =
  | NZ : zero nat_s
  | NS : 'a nat_s -> ('a nat_s) nat_s

type (_, _) natlist =
  | Nil  : ('a, zero nat_s) natlist
  | Cons : 'a * ('a, 'n) natlist -> ('a, 'n nat_s) natlist

type 'a natlist_any = NL : 'n nat_s * ('a, 'n nat_s) natlist -> 'a natlist_any
  
type nat = Nat : 'n nat_s -> nat

type (_, _) eq = Refl : ('a, 'a) eq

let rec natlist_iter : type n. ('a -> 'b) -> ('a, n) natlist -> ('b, n) natlist = fun f ->
  function
  | Nil -> Nil
  | Cons (x, xs) -> Cons(f x, natlist_iter f xs)

let rec natlist_concat_map : type n. ('a -> 'b list) -> ('a, n) natlist -> 'b list = fun f ->
  function
  | Nil -> []
  | Cons (x, xs) -> f x @ natlist_concat_map f xs

let rec natlist_to_list : type a n. (a, n) natlist -> a list =
  function
  | Nil -> []
  | Cons (x, xs) -> x :: natlist_to_list xs

let rec natlist_of_list : type a. a list -> a natlist_any = function
  | [] -> NL (NZ, Nil)
  | x :: xs ->
      let NL (n, tail) = natlist_of_list xs in
      NL (NS n, Cons (x, tail))


let nat_of_int (n : int) : nat =
  if n < 0 then failwith "negative nat"
  else
    let rec go (k : int) : nat =
      if k = 0 then Nat NZ
      else
        let (Nat prev) = go (k - 1) in
	    Nat (NS prev)
    in
    go n

let rec int_of_nat (n : nat) : int =
  let (Nat n) = n in
  match n with
  | NZ -> 0
  | NS n -> int_of_nat (Nat n) + 1

let rec nat_eq : type a b. a nat_s -> b nat_s -> (a, b) eq option =
 fun a b ->
  match (a, b) with
  | NZ, NZ -> Some Refl
  | NS a', NS b' ->
      (match nat_eq a' b' with
      | Some Refl -> Some Refl
      | None -> None)
  | _ -> None
