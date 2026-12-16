(** Kolasiński, Lemma 9.22, immediately before eq:ip:tilt.
    The actual differential of the scalar matching-distance
    extension represents the approximate differential on the
    measurable base. Use the full-density core as in Federer
    2.9.11 and 3.1.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialLipschitzBound
  EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic MeasureUP MeasureBasic
  EuclideanFullDensityCore EuclideanApproximateContext MeasureSetDensity CenteredBallRelations
  LocalZeroDensity CoveringFamilyUP PartialFunctionUP
  ApproximateDifferentialUP OrdinaryDifferentialOnDensityDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingExtensionDerivative.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m.+1).
Local Notation IP := (@euclidean_inner_productP R m.+1).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation Leb := (@euclidean_lebesgue_measure R m.+1).
Local Notation density := (@measure_set_density R X Leb (@centered_closed_ball_relation R X)).
Variables (A : set X) (f K : X -> R^o) (D : X -> Hom E R^o).
Local Notation differentiable := [set x | has_norm_differential N abs setT K x (D x)].

Theorem mk2_9_22_matching_extension_derivative :
  measure_measurable Leb A -> (forall x, A x -> f x = K x) ->
  measure_almost_everywhere Leb differentiable ->
  measure_almost_everywhere_on Leb A [set x | has_approximate_differential abs A f x (D x)].
Proof.
move=> measured agrees actual.
have measure_Leb := @euclidean_lebesgue_is_measure R m.+1.
have [S [inside [null_S full_density]]] := @euclidean_full_density_core_exists R m.+1 A measured.
have on_S : measure_almost_everywhere_on Leb A S := null_S.
apply: (@measure_almost_everywhere_on_implication R X Leb _ _).2.
have regular := measure_almost_everywhere_and measure_Leb actual
  ((@measure_almost_everywhere_on_implication R X Leb A S).1 on_S).
apply: (@measure_almost_everywhere_mono R X Leb measure_Leb _ _ _ regular).
move=> x [diff_x in_S] Ax.
have full_A : partial_function_graph (density (~` A)) x 0%E.
  apply: (@local_zero_density_mono R X Leb _ (~` A) (~` S) setT x
    (euclidean_approximate_context R m.+1) openT I _ (full_density x (in_S Ax))).
  by move=> y _ not_A Sy; exact: not_A (inside y Sy).
exact: (@ordinary_differential_on_density_domain R m R^o abs (scalar_absolute_value_norm R)
  A f K x (D x) agrees Ax full_A diff_x).
Qed.

Lemma mk2_9_22_matching_extension_derivative_bound (L : R) x :
  has_norm_differential N abs setT K x (D x) ->
  (forall a b, `|K a-K b| <= L*N (a-b)) ->
  forall h, `|D x h| <= L*N h.
Proof.
exact: (@norm_differential_global_lipschitz_bound R E R^o N abs (inner_norm_real_norm IP)
  (scalar_absolute_value_norm R) K x (D x) L).
Qed.

End DecayMatchingExtensionDerivative.
