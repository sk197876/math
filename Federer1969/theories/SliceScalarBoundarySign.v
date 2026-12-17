(** Federer (1969), 4.3.4, p. 441: the smooth boundary identity in
    the one-dimensional case of the defining pairing in 4.3.1,
    by the graded product and boundary law of 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms
  CurrentSpaces CurrentEvaluation CurrentBoundary CurrentContraction CurrentDegreeTransport
  CurrentDegreeTransportIdentity
  CurrentTestExteriorDerivative SmoothCurrentExteriorDerivative CurrentTestFormProduct
  CurrentScalarBoundaryContraction SmoothTestSpaces SmoothTestEvaluation
  MapSliceSmoothContraction MapSliceImage ComassWedgeSymmetry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarBoundarySign.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation DT d := (@current_test_space R h2 n U hU d).
Local Notation E d := (@current_smooth_space R h2 n U hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 n U hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation tv d := (@current_test_value R h2 n U hU d).
Local Notation val d := (@current_value R h2 n U hU d).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation P a b := (@current_contraction R h2 n a b U hU).
Local Notation Tprod a b := (@current_test_form_product R h2 n a b U hU).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation TrDT a b H := (@current_test_degree_transport R h2 n U hU a b H).
Local Notation de := (@current_test_exterior_derivative R h2 n 0%N U hU).
Local Notation sd := (@smooth_current_exterior_derivative R h2 n 0%N U hU).

(** Source for [slice_scalar_test_wedge_swap]: the sign in 4.3.1,
    p. 435, when moving the target degree-one form from the first
    to the second slot in the test product. Supporting lemma. *)
Local Lemma slice_scalar_test_wedge_swap (psi : DT m) (chi : DT 1%N) :
  TrDT _ _ (addn1 m) (Tprod m 1 (inc m psi) chi) =
    (-1:R)^+m *: Tprod 1 m (inc 1%N chi) psi.
Proof.
apply: (smooth_test_values_extensional (hE m.+1))=> x hx.
change (tv m.+1 (TrDT _ _ (addn1 m) (Tprod m 1 (inc m psi) chi)) x =
  smooth_test_values_hom (hE m.+1)
    ((-1:R)^+m *: Tprod 1 m (inc 1%N chi) psi) x).
rewrite linearZ.
change (tv m.+1 (TrDT _ _ (addn1 m) (Tprod m 1 (inc m psi) chi)) x =
  (-1:R)^+m *: tv m.+1 (Tprod 1 m (inc 1%N chi) psi) x).
rewrite current_test_degree_transport_values !current_test_form_product_values //.
rewrite [in LHS]form_wedge_reindex_swap muln1.
have -> : addn1 m = esym (addnC 1 m) := eq_irrelevance _ _.
rewrite (@current_test_form_product_values R h2 n 1 m U hU (inc 1%N chi) psi x hx).
exact: map_slice_form_reindex_scale.
Qed.

(** Source for [slice_scalar_smooth_boundary_sign]: apply the first
    equation of 4.3.4, p. 441, to the actual compact test chi in
    degree zero, and retain the sign of the test pairing of 4.3.1. *)
Lemma slice_scalar_smooth_boundary_sign (T : C m.+1) (psi : DT m) (chi : DT 0%N) :
  val 0%N (bd 0%N (P m 1 (inc m psi) (TrC _ _ (esym (addn1 m)) T))) chi =
  (-1:R)^+m * val m (P 0 m (inc 0%N chi) (bd m T) -
    bd m (P 0 m.+1 (inc 0%N chi) T)) psi.
Proof.
have hRule := @current_scalar_boundary_contraction R h2 n m U hU T (inc 0%N chi).
rewrite current_degree_transport_identity in hRule.
have hDiff : P 0 m (inc 0%N chi) (bd m T) - bd m (P 0 m.+1 (inc 0%N chi) T) =
    P 1 m (sd (inc 0%N chi)) T.
  by rewrite hRule opprB addrA addrAC subrr add0r.
rewrite hDiff current_boundary_evaluation !current_contraction_evaluation
  current_degree_reverse_evaluation slice_scalar_test_wedge_swap linearZ.
by rewrite current_test_exterior_derivative_inclusion.
Qed.
End SliceScalarBoundarySign.
