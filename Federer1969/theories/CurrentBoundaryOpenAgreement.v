(** Federer (1969), 4.1.31(2), pp.389–390:
    agreement on every original test in
    an open patch passes to the actual
    boundaries there. This supporting locality
    step uses only that the original
    test exterior derivative preserves support. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry CurrentBoundary CurrentTestExteriorDerivative
  CurrentSupportAgreement
  CurrentBoundarySupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_boundary_open_agreement]: the
    local boundary comparison of 4.1.31(2).
    Both currents are arbitrary, and no
    mass or normality is needed.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem current_boundary_open_agreement (R : realType) (h2 : (1+1:R)!=0) n j
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T S : @current_space R h2 n U hU j.+1) (W : set (R_n R n)) :
  @open (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) W ->
  (forall phi : @current_test_space R h2 n U hU j.+1,
    @current_test_support R h2 n j.+1 U hU phi `<=` W ->
    @current_value R h2 n U hU j.+1 T phi=@current_value R h2 n U hU j.+1 S phi) ->
  @current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU T-@current_boundary R h2 n j U hU S) `<=` U `\` W.
Proof.
move=> hW hAgree.
apply: (@current_support_difference_agreement R h2 n j U hU
  (@current_boundary R h2 n j U hU T) (@current_boundary R h2 n j U hU S) W hW).
move=> phi hPhi.
rewrite !current_boundary_evaluation.
apply: hAgree=> x hx.
exact: (@hPhi x (@current_test_exterior_support_subset R h2 n j U hU phi x hx)).
Qed.
