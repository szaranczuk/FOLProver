# FOL Prover

An OCaml library for representing and constructing first-order logic (FOL) proofs, with a formula parser and tactic mode.

## Build and tests

```bash
dune build
dune runtest
```

To open in REPL

```bash
dune utop
```

## Short implementation overview

Variables are represented with typed de Bruijn indices (GADTs), while binder names (`forall x`, `exists y`) are mostly presentation-level metadata. 

User provides a proof using interactive tactics, which is then compiled into a tree where each node corresponds to some inference rule of first order logic. This tree is then validated and transformed into a theorem. 

Tactic mode is implemented by a zipper structure on proof tree.

- `src/nat.ml`: Peano-style type encodings and helper GADTs (`nat_s`, `vartype`, `natlist`).
- `src/formulas.ml`: term/formula AST, substitution, de Bruijn lifting/lowering, pretty-printing.
- `src/logic.ml`:
  - `Theorem`: environments, theorems, variable/environment operations.
  - `Logic`: proof tree, raw inference rules of first order logic
  - `ProofZipper`: zipper structure on proof tree
- `src/formula_lexer.mll` + `src/formula_parser.mly`: lexer/parser (ocamllex + menhir).
- `src/parse_formulas.ml`: compilation from untyped AST into typed terms/formulas.
- `src/prover.ml`: main backend of interactive prover
- `src/proverapi.ml`: high-level string-based API.
- `src/peano.ml`: example proofs for peano arithmetic


## Available options (ProverAPI)

Create an interactive proof with:

- `proof : string list -> (string * string) list -> string -> interactive_proof`

Arguments:
- list of free variable names,
- list of assumptions `(name, formula)`,
- goal formula.

### Basic tactics

- `intro` 
- `exact`, `apply` (where user provides new theorem to proof)
- `exact_assm`, `apply_assm` (where user provides theorem from assumptions list)
- `apply_thm` (where user provide external theorem)
- `qed` (for transforming proof into theorem)

### Quantifiers

- `specialize_assm` (universal elimination)
- `specialize_at_assm` (do universal elimination at some assumption and add result to environment)
- `generalize_assm` (universal introduction)
- `use_assm`, `use` (existantial introduction)
- `have` (existential elimination)
- `have_axiom` (add some axiom from theory to environment)

### Connectives

- `split` (conjunction introduction)
- `left`, `right` (conjunction elimination)
- `inleft`, `inright` (disjunction introduction)
- `cases` (disjunction elimination)
- `trivial` (top introduction)

See `src/proverapi.mli` for exact types.

## Formula and term parsing

Public parsing functions are in `src/parse_formulas.mli`:

- formulas: `parse_formula`, `parse_formula_env`, and `_exn` variants
- terms: `parse_term`, `parse_term_env`, and `_exn` variants

## Status

This repository is under active/experimental development (API may change).
