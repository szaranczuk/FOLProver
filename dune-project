(lang dune 3.13)
(name fol_prover)
(generate_opam_files true)
(using menhir 3.0)

(package
 (name fol_prover)
 (synopsis "FOL Prover library")
 (depends
  (ocaml (>= 5.2))
  dune
  utop
  alcotest
  menhir))
