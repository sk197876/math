(** Federer (1969), 4.1.31(1), p. 389:
    H^m restricted to B is finite
    on every compact subset of U.
    Its actual trace on the original
    open U is therefore Radon. The
    submanifold is Borel by the earlier
    countable compact-cover theorem. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerOwnNormTopology EuclideanSubmanifoldUP SubmanifoldBorel
  CurrentDomain MeasureUP MeasureRestriction TopologicalBorel BorelRegularRestriction
  HausdorffMeasure HausdorffClosedCoverAgreement RadonMeasureUP
  OpenSubspaceMeasure SubspaceBorelRegularMeasure CurrentLocallyFiniteBorelTraceRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_measure_radon]:
    the actual measure used in
    4.1.31(1), p. 389, on arbitrary
    original U. The printed compact
    finiteness is retained literally; B
    need not be relatively closed and
    its total Hausdorff measure may be infinite. *)
Theorem submanifold_orientation_measure_radon (R : realType) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n)) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R XT m in
  @is_euclidean_submanifold R n m 1 B ->
  (forall K : set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E) ->
  let tau := @open_subspace_measure R XT U (measure_restrict H B) in
  is_measure tau /\ @is_radon_measure R (current_domain R n U) tau.
Proof.
move=> XT H hB hFinite tau.
have hH := @hausdorff_measure_is_measure R XT m.
have hHBorel := @hausdorff_measure_borel_regular R XT m.
have hBBorel : @borel_set XT B.
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).1
    (@euclidean_submanifold_borel R n m 1 B hB).
have hGamma := measure_restrict_is_measure hH B.
have hGammaRegular := borel_regular_restrict_borel hH hHBorel hBBorel.
split; first exact: subspace_image_measure_laws hGamma.
exact: (@current_locally_finite_borel_trace_radon R n U hU
  (measure_restrict H B) hGamma hGammaRegular hFinite).
Qed.
