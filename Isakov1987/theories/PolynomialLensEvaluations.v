(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    A coefficient vector is determined by the polynomial on
    any nonempty open lens. Apply the polynomial identity
    property before choosing the independent evaluation rows. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormTopologyAdapters HilbertFormCompactness RealNormUP NormMetric
  PolynomialFunctions FiniteInnerScalarPolynomialAnalytic AnalyticIdentityOpenZero
  NormSpaceConnected LinearBasis.
From Isakov1987 Require Import PointEvaluationBasis.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolynomialLensEvaluations.
Variables (R : realType) (n d : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation C := (R_n R d).
Local Notation dot := (@euclidean_inner_product R d).
Variables (U : set X) (row : X -> C).

Theorem isakov_lemma_1_polynomial_lens_evaluations :
  open U -> U !=set0 ->
  (forall c, exists p : PolynomialFunction E R^o, p =1 fun x => dot c (row x)) ->
  (forall c, (forall x, dot c (row x) = 0) -> c = 0) ->
  exists points : 'I_d -> X,
    (forall j, U (points j)) /\ is_basis (fun j => row (points j)).
Proof.
move=> open_U nonempty polynomial separates.
have [b Ub] := nonempty.
apply: (@isakov_lemma_1_point_evaluation_basis R X d U row)=> c zero_U.
have [p eval] := polynomial c.
apply: separates=> x; rewrite -eval.
have connected_X := @real_norm_space_connected R E (inner_norm IP) hN.
have analytic := @finite_inner_scalar_polynomial_analytic R E (@euclidean_inner_product R n) IP
  n _ (@coordinate_basisP R n) p.
have norm_open : @open (real_norm_metric_space hN) U.
  exact: (inner_norm_openP IP U).1 open_U.
exact: (@analytic_identity_open_zero R E R^o (inner_norm IP) (fun t => `|t|) hN
  (@scalar_absolute_value_norm R) setT U p b connected_X analytic norm_open Ub
  (subsetT U) (fun y Uy => etrans (eval y) (zero_U y Uy)) x Logic.I).
Qed.

End PolynomialLensEvaluations.
