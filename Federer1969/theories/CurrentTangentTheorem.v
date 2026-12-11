(** Federer (1969), 4.3.17(1), pp. 457–458. At H^m almost
    every point of positive upper density, actual rescalings of
    the locally rectifiable current converge locally flat to
    its actual oriented tangent-plane current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness CurrentSpaces CurrentIntegrationCriterion
  CurrentSupportGeometry CurrentNullCorollaryAboveDimension
  IntegralCurrentClassesUP HausdorffMeasure MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic CurrentTangentStatement
  CurrentTangentPositiveSupport CurrentTangentLocalMass
  CurrentTangentLocalPassage
  CurrentTangentDegreeZero CurrentTangentCompactEndpoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Rep m := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation LocalRect m := (@is_locally_rectifiable_current R h2 n Full
  hFull m).

(** Source for [federer_4_3_17_1]: the exact positive-density
    conclusion of Federer 4.3.17(1), p. 457. The orientation
    belongs to its original maximal partial graph. *)
Theorem federer_4_3_17_1 (T : C m) (hT : Rep m T) :
  LocalRect m T -> @current_has_original_tangent_limit_almost R h2 n m T hT.
Proof.
case: m T hT=> [|j] T hT hTR.
- have hH := @hausdorff_measure_is_measure R IT 0%N.
  apply: (@measure_null_subset R IT (hausdorff_measure 0%N) hH _ set0 _
    (measure_empty hH)).
  move=> b [hb hNot]; exfalso; apply: hNot.
  exact: (@federer_4_3_17_1_degree_zero R h2 n b T hT hTR hb).
case: (leqP j.+1 n)=> hDim.
- apply: (@current_tangent_locally_rectifiable_passage R h2 n j.+1
    (ltn0Sn j) T hT hTR).
  exact: (@current_tangent_compact_endpoint R h2 n j hDim).
have hH := @hausdorff_measure_is_measure R IT j.+1.
apply: (@measure_null_subset R IT (hausdorff_measure j.+1) hH _ set0 _
  (measure_empty hH)).
move=> b [hb _].
apply: (@current_null_corollary_above_dimension_support R h2 n j.+1
  hDim Full hFull T).
exact: (@current_tangent_positive_density_in_support R h2 n j.+1 T hT b hb).
Qed.

(** Source for [federer_4_3_17_1_locally_rectifiable]:
    The printed local rectifiability hypothesis supplies the witness for
    original variation, with no extra premises. This supports Federer
    4.3.17(1), pp. 457–458. *)
Corollary federer_4_3_17_1_locally_rectifiable (T : C m) (hT : LocalRect m T) :
  @current_has_original_tangent_limit_almost R h2 n m T
    (@current_tangent_locally_rectifiable_representable R h2 n m hFull T hT).
Proof. exact: federer_4_3_17_1 hT. Qed.
End CurrentTangentTheorem.
