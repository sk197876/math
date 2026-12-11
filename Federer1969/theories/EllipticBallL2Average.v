(** Federer (1969), 5.2.1, p. 532, third display. The average of
    the squared local (L^2) norms equals the ball volume times
    the squared global (L^2) norm. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals boolp
  constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP CoveringFamilyUP MetricClosedBalls
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedFunctionMeasurability RestrictedTotalLone
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic ExtendedRealOrderTopology ExtendedPositivePower
  ParameterizedIntegral SummableRealFunctionUP TotalScalarCutoff
  MeasurableTotalExtension HilbertFormCompactness MeasureLpNormAlmostEquality
  EllipticL2 EllipticL2SquaredIntegral EllipticEuclideanBallAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_ball_l2_average]: Federer 5.2.1, p. 532,
    third display. Both sides use the same Euclidean Lebesgue measure.
    Its ball measure is (alpha(m)r^m) by 2.7.16, p. 135. The
    nonnegative extended integral allows an infinite global square norm. *)
Theorem elliptic_ball_l2_average (R : realType) (m : nat)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (f : inner_metric_space (@euclidean_inner_productP R m) -> inner_metric_space hB)
    (r : R) :
  (0 < r)%R ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total f) ->
  is_measure_integral (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun b => extended_positive_power
      (elliptic_ball_l2_norm b r (partial_function_total f)) 2%R : extended_real_line R))
    ((euclidean_unit_ball_volume R m*r^+m)%:E *
     extended_positive_power (elliptic_l2_norm
       (@euclidean_lebesgue_measure R m) (partial_function_total f)) 2%R).
Proof.
move=> hr hf.
pose X := inner_metric_space (@euclidean_inner_productP R m).
pose mu := @euclidean_lebesgue_measure R m.
have hm := euclidean_lebesgue_is_measure R m.
pose w (x : X) := (inner_norm hB (f x)^+2)%R.
have hGlobal := elliptic_total_l2_squared_integral hm hf.
have hAverage := @elliptic_euclidean_ball_average R m r w _
  hr (fun x => sqr_ge0 _) hGlobal.
apply: (@measure_integral_graph_equivalent R [the choiceType of X] mu _ _ _ _ hAverage)=> b z.
rewrite (parameterized_integral_specification mu _ b z).
pose A := metric_open_ball b r.
have hA := (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)) A
  (metric_open_ball_open b r).
have hRestricted := measurable_function_for_restricted_measure hm A hf.
have hIntegral := elliptic_total_l2_squared_integral
  (measure_restrict_is_measure hm A) hRestricted.
have hLocal := (@restricted_real_integral_cutoff_iff R [the choiceType of X]
  mu hm A w _ hA).1 hIntegral.
change (is_measure_integral mu (real_total_integrand (total_scalar_cutoff A w)) z <->
  extended_positive_power (elliptic_ball_l2_norm b r (partial_function_total f)) 2%R = z).
split.
- move=> hZ; exact: (measure_integral_unique hLocal hZ).
- by move=> <-.
Qed.

(** Source for [elliptic_partial_ball_l2_average]: Federer 5.2.1,
    p. 532, third display, with Lebesgue measurable fields as
    in 2.3.2, p. 73. The field may have a proper conull domain.
    A measurable extension preserves the norm on every ball. *)
Theorem elliptic_partial_ball_l2_average (R : realType) (m : nat)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function (inner_metric_space (@euclidean_inner_productP R m))
      (inner_metric_space hB)) (r : R) :
  (0 < r)%R ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m) f ->
  is_measure_integral (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun b => extended_positive_power
      (elliptic_ball_l2_norm b r f) 2%R : extended_real_line R))
    ((euclidean_unit_ball_volume R m*r^+m)%:E *
     extended_positive_power (elliptic_l2_norm
       (@euclidean_lebesgue_measure R m) f) 2%R).
Proof.
move=> hr hf.
pose X := inner_metric_space (@euclidean_inner_productP R m).
pose mu := @euclidean_lebesgue_measure R m.
have hm := euclidean_lebesgue_is_measure R m.
have [g [_ [hfg hg]]] := @measurable_function_total_extension R
  [the choiceType of X] (inner_metric_space hB) mu hm f 0%R hf.
have hNormSame (nu : set X -> \bar R) :
    is_measure nu -> is_measure_measurable_function nu f ->
    is_measure_measurable_function nu (partial_function_total g) ->
    measure_almost_equal nu f (partial_function_total g) ->
    elliptic_l2_norm nu f = elliptic_l2_norm nu (partial_function_total g).
  move=> hnu hfm hgm heq.
  apply: (@measure_lp_norm_almost_equal R [the choiceType of X]
    V (inner_norm hB) (inner_norm_real_norm hB) nu hnu 2%R f
    (partial_function_total g) _ (elliptic_inner_norm_measurable hnu hfm)
    (elliptic_inner_norm_measurable hnu hgm) heq).
  by rewrite ler1n.
have hBallSame b :
    elliptic_ball_l2_norm b r f = elliptic_ball_l2_norm b r (partial_function_total g).
  pose A := metric_open_ball b r.
  have hRestrict := measure_restrict_is_measure hm A.
  apply: (hNormSame (measure_restrict mu A) hRestrict).
  - exact: (measurable_function_for_restricted_measure hm A hf).
  - exact: (measurable_function_for_restricted_measure hm A hg).
  - apply: (@measure_null_subset R [the choiceType of X] mu hm _ _ _ hfg).
    by move=> x [_ hx].
have hOuter : (fun b => extended_positive_power (elliptic_ball_l2_norm b r f) 2%R) =
    (fun b => extended_positive_power
      (elliptic_ball_l2_norm b r (partial_function_total g)) 2%R).
  apply: funext=> b; by rewrite hBallSame.
rewrite hOuter (hNormSame mu hm hf hg hfg).
exact: (@elliptic_ball_l2_average R m V B hB g r hr hg).
Qed.
