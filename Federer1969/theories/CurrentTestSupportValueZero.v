(** Federer (1969), 4.1.1, pp.344–345,
    supporting the local current chart in
    4.1.31: an original compact test
    supported in W vanishes at every
    point outside W, including outside U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms CurrentSpaces CurrentTestOutside CurrentSupportGeometry SmoothFunctionSupport
  SmoothTestSpaces SmoothTestEvaluation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_test_value_outside_support_bound]:
    nonzero values in U belong to
    actual support; the preceding actual test
    realization is zero outside U.
    See Federer 4.1.1, pp. 344–345. *)
Theorem current_test_value_outside_support_bound (R : realType) (h2 : (1+1:R)!=0)
    n m (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (phi : @current_test_space R h2 n U hU m) (W : set (R_n R n)) :
  @current_test_support R h2 n m U hU phi `<=` W ->
  forall x,~W x -> @current_test_value R h2 n U hU m phi x=0.
Proof.
move=> hSupport x hOutside.
case: (pselect (U x))=> [hx|hx].
- apply: contrapT=> hNonzero; apply: hOutside.
  apply: (@hSupport x); split; first exact: hx.
  exact: (@subset_closure (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) _ x hNonzero).
- exact: (@current_test_value_outside R h2 n m U hU phi x hx).
Qed.
