(** Kolasiński, Lemma 9.19, eq:THXg-v. On a good fibre the
    differential of the average is the average of the differentials.
    Expand the common Hessian term using the sheet fluxes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ring.
From Federer Require Import Hom Bilinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayEquationDefectAlgebra.
Variables (R : realType) (H : lmodType R) (Q : nat).
Variables (g u : H) (sheet : 'I_Q -> H) (flux : H -> R^o) (Hess : Hom H R^o).
Local Notation q := (Q%:R : R).

Theorem mk2_9_19_good_fibre_flux_identity :
  (0 < Q)%N -> g = q^-1 *: (\sum_j sheet j) ->
  q*(flux g-flux u) =
    q*(flux g-flux u-Hess (g-u)) +
    \sum_j (Hess (sheet j-u)-(flux (sheet j)-flux u)) +
    \sum_j flux (sheet j)-q*flux u.
Proof.
move=> Q0 average.
have q0 : q != 0 by rewrite pnatr_eq0 -lt0n.
have averaged : Hess g = (q^-1 * (\sum_j Hess (sheet j)) : R).
  rewrite average (linZ (hom_linear Hess)).
  change (q^-1 * Hess (\sum_j sheet j) = q^-1 * (\sum_j Hess (sheet j))).
  congr (_ * _); exact: (linear_sum (hom_as_linear Hess)).
have sum_dev : \sum_j Hess (sheet j-u) = (\sum_j Hess (sheet j))-q*Hess u.
  rewrite (eq_bigr (fun j => Hess (sheet j)-Hess u)); last by move=> j _; exact: (linB (hom_linear Hess)).
  rewrite sumrB sumr_const card_ord -mulr_natr; ring.
have linear_term : q*Hess (g-u) = \sum_j Hess (sheet j-u).
  by rewrite sum_dev (linB (hom_linear Hess)) averaged mulrBr mulrA mulfV // mul1r.
have flux_dev : \sum_j (flux (sheet j)-flux u) = (\sum_j flux (sheet j))-q*flux u.
  rewrite sumrB sumr_const card_ord -mulr_natr; ring.
rewrite sumrB flux_dev -linear_term.
ring.
Qed.

End DecayEquationDefectAlgebra.
