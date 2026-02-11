{
open Formula_parser

exception SyntaxError of string

let keyword_or_ident (s : string) =
  match String.lowercase_ascii s with
  | "forall" -> FORALL
  | "exists" -> EXISTS
  | "top" | "true" -> TOP
  | "bot" | "false" -> BOT
  | _ -> IDENT s
}

let whitespace = [' ' '\t' '\r' '\n']+
let alpha = ['A'-'Z' 'a'-'z' '_']
let digit = ['0'-'9']
let ident_char = ['A'-'Z' 'a'-'z' '0'-'9' '_' '\'']
let symbol_char = ['=' '<' '>' '+' '-' '*' '/' '^' '%' '$' '#' '@' '&' '!' '?' ':' '~' '|']

rule read = parse
  | whitespace { read lexbuf }
  | "(*" { comment lexbuf; read lexbuf }
  | "->" | "=>" | "→" { IMPLIES }
  | "/\\" | "&&" | "∧" { AND }
  | "\\/" | "||" | "∨" { OR }
  | "∀" { FORALL }
  | "∃" { EXISTS }
  | "⊤" { TOP }
  | "⊥" { BOT }
  | "(" { LPAREN }
  | ")" { RPAREN }
  | "," { COMMA }
  | "." { DOT }
  | "≤" as s { IDENT s }
  | "⋅" as s { IDENT s }
  | alpha ident_char* as id { keyword_or_ident id }
  | digit+ as n { IDENT n }
  | symbol_char+ as s { IDENT s }
  | eof { EOF }
  | _ as c { raise (SyntaxError (Printf.sprintf "Unexpected character: %C" c)) }

and comment = parse
  | "*)" { () }
  | eof { raise (SyntaxError "Unterminated comment") }
  | _ { comment lexbuf }
