(lang dune 3.13)
(name fol_prover)
(generate_opam_files true)

(package
 (name fol_prover)
 (synopsis "FOL Prover library")
 (depends
  (ocaml (>= 5.2))
  dune
  utop
  alcotest
  ppxlib
  ppx_deriving))
