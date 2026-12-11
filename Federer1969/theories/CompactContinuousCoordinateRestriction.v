(** Federer (1969), 4.1.29, p. 387, separability assertion:
    restrict an actual continuous field's scalar coordinate to an
    original compact set. This is an element of the already sealed
    compact scalar-function space from 2.5.20, p. 114. The
    compact-coordinate coding never extends an arbitrary scalar
    function by zero across the boundary of the compact set. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import RealMetricBackground
  Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology ScalarNormExtendedEmbedding
  MetricSubsetBackground CompactMetricSubset CompactSupportFunctionUP
  CompactFunctionSpaceUP CompactFunctionSpace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCoordinateRestriction.
Variable R : realType.
Variable X : metricType R.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable K : set X.
Hypothesis hK : @compact X K.
Local Notation KY := [the metricType R of metric_subset K].

(** Source for [compact_continuous_coordinate_restriction]:
    the actual scalar-coordinate restriction used for countable
    compact-coordinate approximation in 4.1.29, p. 387.
    Boundedness of the coordinate is explicit here and follows
    from the existing finite-dimensional linear bound in the
    multivector application. Empty K is included. *)
Theorem compact_continuous_coordinate_restriction
    (L : Hom V R^o)
    (hL : norm_bounded_linear N (fun t : R^o => `|t|) L)
    (f : X -> real_norm_metric_space hN) (hF : continuous f) :
  exists u : compact_function_space R KY,
    forall z : KY, @compact_function_evaluate R KY u z=L (f (val z)).
Proof.
pose g := fun z : KY => L (f (val z)).
have hLinear := @norm_bounded_linear_continuous R V R^o
  N (fun t : R^o => `|t|) hN (@scalar_absolute_value_norm R) L hL.
have hContinuous : continuous (g : KY -> real_line_metric R).
  move=> z.
  have hRestriction := @continuous_comp KY X (real_norm_metric_space hN)
    (fun z : KY => (val z : X)) f z
    (@metric_subset_inclusion_continuous R X K z) (hF (val z)).
  have hCoordinate := continuous_comp hRestriction (hLinear (f (val z))).
  exact: (continuous_comp hCoordinate
    (@scalar_norm_real_identity_continuous R (g z))).
have hWhole : @compact KY setT := @compact_metric_subset_whole R X K hK.
have hSupport : @compact KY (@real_function_support R KY g).
  exact: (@subclosed_compact KY (@real_function_support R KY g) setT
    (@real_function_support_closed R KY g) hWhole (@subsetT _ _)).
have [u hValue] := @compact_function_evaluation_surjective R KY
  (compact_function_space R KY) (@compact_function_evaluate R KY)
  (@compact_function_space_specification R KY) g (conj hContinuous hSupport).
exists u=> z; exact: (congr1 (fun q : KY -> R => q z) hValue).
Qed.
End CompactCoordinateRestriction.
