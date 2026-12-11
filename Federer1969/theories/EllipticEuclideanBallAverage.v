(** Federer (1969), 5.2.1, p. 532. Average the local squared
    integral over the centres of open Euclidean balls of fixed radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  PartialFunctionBasic MeasureUP MeasureIntegralUP MeasureRestriction
  MeasureBasic BorelRegularMeasureUP CountablyMeasurableProduct
  CountablyMeasurableFunctions CountablyMeasurableNullModification ExtendedRealOrderTopology
  ProductMeasure ProductFunctionMeasurability ProductBorelRectangles
  CountableOrderIntervals CoveringFamilyUP MetricClosedBalls MetricPairDistance
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology EuclideanLebesgueHaar EuclideanLebesgueDimensions
  EuclideanBallVolume CharacteristicFunctionUP CharacteristicFunctionSealed MeasurableNormedCharacteristic
  TotalScalarArithmetic ScalarCountableEmbedding SummableRealFunctionUP
  SummableRealNormed TotalScalarCutoff ParameterizedIntegral
  EllipticBallAveragingFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section BallAverage.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hmu := (euclidean_lebesgue_is_measure R m).
Local Notation M := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation nu := (product_measure hmu hmu).

(** Source for [elliptic_joint_ball_locus_measurable]: Federer 5.2.1,
    p. 532, the joint locus of centres and points in the displayed ball
    average is open, by continuity of the Euclidean distance. *)
Lemma elliptic_joint_ball_locus_measurable (r : R) :
  measure_measurable nu [set p : X * X | (mdist p.1 p.2 < r)%R].
Proof.
have [U hU] := euclidean_countable_open_base R m.
have hOpen := borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m).
apply: (@product_open_sets_measurable R X X mu mu hmu hmu U U hU hU hOpen hOpen).
pose d (p : X * X) := (mdist p.1 p.2 : real_line_metric R).
change (open (d @^-1` [set y : real_line_metric R | (y < r)%R])).
apply: open_comp=> [p _|].
- exact: metric_pair_distance_continuous.
- exact: order_strict_lower_ray_open.
Qed.

(** Source for [elliptic_euclidean_ball_average]: Federer 5.2.1,
    p. 532, third display. Fubini applied to the squared-norm
    integrand multiplies its total integral by the volume
    \(\alpha(m)r^m\). The formula includes infinite integrals. *)
Theorem elliptic_euclidean_ball_average (r : R) (u : X -> R) (a : \bar R) :
  (0 < r)%R -> (forall x, (0 <= u x)%R) ->
  is_measure_integral mu (real_total_integrand u) a ->
  is_measure_integral mu
    (parameterized_integral mu (fun b =>
      real_total_integrand (total_scalar_cutoff (metric_open_ball b r) u)))
    ((euclidean_unit_ball_volume R m*r^+m)%:E*a).
Proof.
move=> hr hu ha.
pose c := (euclidean_unit_ball_volume R m*r^+m)%R.
have hc : (0 < c)%R := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
apply: (@elliptic_average_of_restrictions_fubini R [the choiceType of X] mu hmu
  (fun b => metric_open_ball b r) u c a hc hu _ ha).
- move=> x.
  have hEq : [set b : X | metric_open_ball b r x] = metric_open_ball x r.
    apply/seteqP; split=> b; by rewrite /metric_open_ball /= metric_sym.
  rewrite hEq; split.
  + apply: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)).
    exact: metric_open_ball_open.
  + have hBall : metric_open_ball x r = [set b : X | (`|b-x| < r)%R].
      apply/seteqP; split=> b;
      by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
    rewrite hBall; exact: euclidean_ball_measure hr.
- pose S := [set p : X * X | (mdist p.1 p.2 < r)%R].
  pose chi := @CharacteristicFunction.value R (X * X)%type S.
  have hChi := (@measurable_normed_characteristic R [the choiceType of (X * X)%type]
    nu (product_measure_is_measure hmu hmu) S chi
    (@CharacteristicFunction.laws R (X * X)%type S)
    (elliptic_joint_ball_locus_measurable r)).1.
  have hU := real_integrand_measurable_scalar_norm hmu ha.1.
  have hPull := @product_measurable_second_function R X X M mu mu hmu hmu u hU.
  have hCut := measurable_total_scalar_product (product_measure_is_measure hmu hmu) hPull hChi.
  have hMeas := scalar_real_integrand_measurable (product_measure_is_measure hmu hmu) hCut.
  have hWhole := product_whole_countably_measurable hmu hmu
    (euclidean_lebesgue_countably_measurable R m) (euclidean_lebesgue_countably_measurable R m).
  have hMatch : (fun p : X * X => (u p.2 * chi p)%R) =
      (fun p : X * X => total_scalar_cutoff (metric_open_ball p.1 r) u p.2).
    apply: funext=> -[b x].
    case: (pselect (S (b,x)))=> hx.
    - rewrite /chi (characteristic_on_set (@CharacteristicFunction.laws R _ S) hx) mulr1.
      by rewrite (total_scalar_cutoff_on u hx).
    - rewrite /chi (characteristic_off_set (@CharacteristicFunction.laws R _ S) hx) mulr0.
      by rewrite (total_scalar_cutoff_off u hx).
  rewrite -hMatch.
  exact: (countably_measurable_function_on_countable_source
    (product_measure_is_measure hmu hmu) (@extended_real_zero_closed R) hWhole hMeas).
Qed.
End BallAverage.
