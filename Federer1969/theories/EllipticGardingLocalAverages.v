(** Federer (1969), 5.2.3, p. 535: the average of the
    two local squared norms gives exactly the error term
    used in Gårding's inequality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanBallVolume CoveringFamilyUP MetricClosedBalls BorelRegularMeasureUP
  ExtendedRealOrderTopology PartialFunctionUP PartialZeroExtension
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableZeroExtension MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAbsoluteSummability
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  ParameterizedIntegral TotalScalarCutoff EllipticEuclideanBallAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalAverages.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Local Notation I := (fun (g : X -> R) (s : R) =>
  is_measure_integral mu (real_total_integrand g) s%:E).
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation ball := (fun b : X => metric_open_ball b eps).

(** Source for [elliptic_finite_ball_integral_field]: the
    continuous compact gradient squares used on p. 535 of
    Federer 5.2.3 produce finite values on every ball. Their
    average is the finite case of 5.2.1, p. 532. *)
Lemma elliptic_finite_ball_integral_field (f : X -> R) (w : R) :
  (forall x, 0 <= f x) -> I f w ->
  exists u : X -> R,
    (forall b, I (total_scalar_cutoff (ball b) f) (u b)) /\
    I u ((alpha * eps ^+ m) * w).
Proof.
move=> hf hw.
have hBall (b : X) : measure_measurable mu (ball b).
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
    (@metric_open_ball_open R X b eps)).
have hExist (b : X) : exists a, I (total_scalar_cutoff (ball b) f) a.
  pose F := real_total_integrand (total_scalar_cutoff (ball b) f).
  have hZ := @measurable_zero_extension R X (extended_real_line R) mu hm
    0 (ball b) (real_total_integrand f) (hBall b) hw.1.
  have hMeas : is_measure_measurable_function mu F.
    apply: (@measurable_function_graph_equivalent R X (extended_real_line R) mu _ _ _ hZ).
    exact: (@real_subset_total_graph R X (ball b) f (total_scalar_cutoff (ball b) f)
      (fun x hx => @total_scalar_cutoff_on R X (ball b) f x hx)
      (fun x hx => @total_scalar_cutoff_off R X (ball b) f x hx)).
  have hDom : measure_almost_everywhere mu
      (partial_extended_le_locus (partial_extended_function_absolute_value F)
      (real_total_integrand f)).
    apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
    pose v := total_scalar_cutoff (ball b) f x.
    exists (`|v|)%:E, (f x)%:E; split.
    - exists v%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin.
    - split; first by apply/real_total_integrand_graph.
      rewrite lee_fin /v.
      case: (pselect (ball b x))=> hx.
      + by rewrite (total_scalar_cutoff_on f hx) (ger0_norm (hf x)).
      + by rewrite (total_scalar_cutoff_off f hx) normr0.
  have hSummable : is_measure_summable mu (real_total_integrand f) by exists w.
  exact: (@measure_dominated_summable R X mu hm _ _ hMeas hSummable hDom).1.
have [u hU] := choice hExist.
exists u; split; first exact: hU.
have hAvg := @elliptic_euclidean_ball_average R m eps f w%:E heps hf hw.
rewrite -EFinM in hAvg.
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hAvg).
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> b _.
exists (u b)%:E; split; last by apply/real_total_integrand_graph.
exact: (parameterized_integral_specification mu _ b (u b)%:E).2 (hU b).
Qed.

(** Source for [elliptic_garding_local_error_average]: the
    sums in the last two lines of the Gårding proof of
    Federer 5.2.3, p. 535. The initial two finite integrals
    are the original whole-space squared norms. *)
Theorem elliptic_garding_local_error_average
    (f g : X -> R) (a s P d : R) :
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  I f a -> I g s ->
  exists u v : X -> R,
    (forall b, I (total_scalar_cutoff (ball b) f) (u b)) /\
    (forall b, I (total_scalar_cutoff (ball b) g) (v b)) /\
    I (fun b => (eps ^+ m)^-1 *
      (2 * P * eps^-1 ^+ 2 * u b + alpha^-1 * d * v b))
      (2 * alpha * P * eps^-1 ^+ 2 * a + d * s).
Proof.
move=> hf hg ha hs.
have [u [hU hu]] := elliptic_finite_ball_integral_field hf ha.
have [v [hV hv]] := elliptic_finite_ball_integral_field hg hs.
exists u, v; split=> //; split=> //.
have h := real_total_integral_scale hm (eps ^+ m)^-1
  (real_total_integral_add hm
    (real_total_integral_scale hm (2 * P * eps^-1 ^+ 2) hu)
    (real_total_integral_scale hm (alpha^-1 * d) hv)).
have hAlpha : alpha != 0 by rewrite gt_eqF //; exact: (euclidean_unit_ball_volumeE R m).2.
have he : eps ^+ m != 0 by rewrite gt_eqF //; exact: exprn_gt0.
have hAE : alpha^-1 * alpha = 1 by rewrite mulVf.
have heE : (eps ^+ m)^-1 * eps ^+ m = 1 by rewrite mulVf.
have hEq : (eps ^+ m)^-1 *
      (2 * P * eps^-1 ^+ 2 * ((alpha * eps ^+ m) * a) +
      alpha^-1 * d * ((alpha * eps ^+ m) * s)) =
    2 * alpha * P * eps^-1 ^+ 2 * a + d * s.
  transitivity ((2 * alpha * P * eps^-1 ^+ 2 * a) * ((eps ^+ m)^-1 * eps ^+ m)
    + d * s * ((eps ^+ m)^-1 * eps ^+ m) * (alpha^-1 * alpha)); first by ring.
  by rewrite hAE heE !mulr1.
by rewrite hEq in h.
Qed.
End LocalAverages.
