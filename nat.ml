type zero = |

type _ s =
  | Z : zero s
  | S : 'a s -> ('a s) s

type (_, _) natlist =
  | Nil  : (zero s) list -> ('a, zero s) natlist
  | Cons : 'a * ('a, 'n) natlist -> ('a, 'n s) natlist
  
type nat = Nat : 'n s -> nat

type (_, _) eq = Refl : ('a, 'a) eq

let rec natlist_iter : type n. ('a -> 'b) -> ('a, n) natlist -> ('b, n) natlist = fun f ->
  function
  | Nil x -> Nil x
  | Cons (x, xs) -> Cons(f x, natlist_iter f xs)

let nat_of_int (n : int) : nat =
  if n < 0 then failwith "negative nat"
  else
    let rec go (k : int) : nat =
      if k = 0 then Nat Z
      else
        let (Nat prev) = go (k - 1) in
	    Nat (S prev)
    in
    go n

let rec int_of_nat (n : nat) : int =
  let (Nat n) = n in
  match n with
  | Z -> 0
  | S n -> int_of_nat (Nat n) + 1

let rec nat_eq : type a b. a s -> b s -> (a, b) eq option =
 fun a b ->
  match (a, b) with
  | Z, Z -> Some Refl
  | S a', S b' ->
      (match nat_eq a' b' with
      | Some Refl -> Some Refl
      | None -> None)
  | _ -> None
