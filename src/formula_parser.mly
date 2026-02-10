%{
open Formula_ast
%}

%token <string> IDENT
%token LPAREN RPAREN COMMA DOT
%token FORALL EXISTS
%token TOP BOT
%token AND OR IMPLIES
%token EOF

%start <Formula_ast.formula> main
%start <Formula_ast.term> term_main

%%

main:
  | formula EOF { $1 }

term_main:
  | term EOF { $1 }

formula:
  | FORALL IDENT DOT formula { Forall ($2, $4) }
  | EXISTS IDENT DOT formula { Exists ($2, $4) }
  | implication { $1 }

implication:
  | and_expr IMPLIES implication { Imp ($1, $3) }
  | and_expr { $1 }

and_expr:
  | and_expr AND or_expr { And ($1, $3) }
  | or_expr { $1 }

or_expr:
  | or_expr OR primary { Or ($1, $3) }
  | primary { $1 }

primary:
  | atom { $1 }
  | LPAREN formula RPAREN { $2 }

atom:
  | TOP { Top }
  | BOT { Bot }
  | IDENT LPAREN term_list RPAREN { Rel ($1, $3) }
  | IDENT { Rel ($1, []) }

term:
  | IDENT LPAREN term_list RPAREN { Fun ($1, $3) }
  | IDENT { Var $1 }
  | LPAREN term RPAREN { $2 }

term_list:
  | separated_list(COMMA, term) { $1 }
