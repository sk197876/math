(** MK2, Lemma 6.16, pp. 21–22.
    The actual gradient of each compact smooth test is measurable
    and square-integrable. Differences of measured L² gradients
    have the corresponding square-integrable lengths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  InnerNorm InnerNormInequalities InnerMetric InnerOwnNormTopology HilbertFormCompactness
  RealNormUP NormMetric NormMetricContinuity NormMetricScaleContinuity
  NormDifferentialUP NormRegularity BorelFunctionBasic
  HomeomorphismUP CurrentMapDifferential
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport Distributions
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic
  MeasureLpPowerIntegral MeasureLpNorm MeasureRealLpMembership PartialNormPower PartialFunctionUP PartialFunctionBasic
  EllipticSystemForms EllipticTestExtension EllipticTestGradient EllipticCompactTestNorm EllipticL2
  TotalScalarLpUP TotalScalarLpClosure RealPower RealPowerContinuity ExtendedPositivePower.
From MK2 Require Import EnergyHessianMeasuredFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyTestGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation E := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hSmooth := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T)).
Local Notation p := ((2:R)%:E).
Local Notation meas F := (is_measure_measurable_function mu (partial_function_total (fun x : T => (F x : W)))).
Local Notation length F := (fun x : T => NH (F x)).
Local Notation L2 F := (total_scalar_lp mu p (length F)).

Local Lemma field_length_measurable (F : X -> H) :
  meas F -> is_measure_measurable_function mu (total_scalar_function (length F)).
Proof.
move=> hF.
have hOwn := @elliptic_inner_norm_measurable R T mu H _ hH _ hm hF.
have hNorm : continuous (fun z : E => (NH z : ST)).
  apply: (@metric_fixed_lipschitz_continuous R E ST _ 1 ler01)=> u v.
  change (`|NH u-NH v| <= 1*NH (u-v)).
  rewrite mul1r.
  exact (@real_norm_change_bound R H NH GH u v).
exact: (@measurable_total_borel_postcomposition R T E ST mu hm F _ hOwn (continuous_borel_function hNorm)).
Qed.

Lemma mk2_6_16_hom_difference_l2 (F G : X -> H) :
  meas F -> meas G -> L2 F -> L2 G -> L2 (fun x => F x-G x).
Proof.
move=> hF hG hLF hLG.
have hDiff := @mk2_6_16_measurable_hom_subtract R m k T mu hm F G hF hG.
have hSum := @total_scalar_lp_add R T mu hm p (length F) (length G) hLF hLG.
apply: (@total_scalar_lp_domination R T mu hm p _ _ hSum (field_length_measurable hDiff)).
move=> x.
rewrite (ger0_norm (inner_norm_nonnegative hH (F x-G x))).
rewrite (ger0_norm (addr_ge0 (inner_norm_nonnegative hH (F x)) (inner_norm_nonnegative hH (G x)))).
rewrite -[NH (G x)]inner_normN; exact: inner_norm_triangle.
Qed.

Lemma mk2_6_16_smooth_test_gradient_l2 (theta : DT) :
  meas (grad theta) /\ L2 (grad theta).
Proof.
have [K hSupp] := smooth_test_support_bound hSmooth theta.
pose C := smooth_compact_carrier K.
have hC := smooth_compact_in_domain K.
have hOff : forall x, ~ C x -> tv theta x = 0.
  exact: (smooth_function_compact_support_iff hSmooth K
    (smooth_test_inclusion hSmooth theta)).1 hSupp.
have hCompact := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_compact_is_compact K).
change (@compact T ((fun x : X => x) @` C)) in hCompact.
rewrite image_id in hCompact.
have hClass := smooth_test_value_smooth hSmooth theta.
have hTest : is_elliptic_system_test U (tv theta) by split=> //; exists C; split=> //; split.
have hDOff x : U x -> ~ C x -> grad theta x = 0.
  move=> hx hnc.
  rewrite -(@elliptic_test_restricted_gradient R m k U (tv theta) hTest).1 //.
  exact: (@elliptic_test_gradient_support R m k (tv theta) C hCompact hOff x hnc).
have hGrad := elliptic_gradient_hilbert_continuous (hClass 1%N).
have [hMeas [a [ha [ha0 _]]]] := @elliptic_compact_test_l2_finite R m H _ hH
  U K (grad theta) hGrad hDOff.
split; first exact: hMeas.
pose D := partial_function_total (fun x : T => (grad theta x : E)).
have hOwn := @elliptic_inner_norm_measurable R T mu H _ hH _ hm hMeas.
have h2 : (1 <= 2 :> R) by rewrite ler1n.
have hPower := @measure_power_integral_from_finite_lp_norm R T H NH GH
  mu hm 2 a D h2 hOwn ha.
pose f := length (grad theta).
have hF := field_length_measurable hMeas.
have hScalarPower : is_measure_integral mu
    (partial_norm_power (fun z : R^o => `|z|) 2 (total_scalar_function f)) (real_power a 2)%:E.
  apply: (measure_integral_graph_equivalent _ hPower)=> x z.
  split.
  - move=> [w [hw hz]]; have e : grad theta x=w := hw.
    exists (f x); split=> //.
    by rewrite (ger0_norm (inner_norm_nonnegative hH _)) /f e.
  move=> [w [hw hz]]; have e : f x=w := hw.
  exists (grad theta x); split=> //.
  by rewrite -e (ger0_norm (inner_norm_nonnegative hH _)) in hz.
have hN := @measure_lp_norm_of_integral R T R^o (fun z : R^o => `|z|) GS
  mu 2 (total_scalar_function f) (real_power a 2)%:E hm h2 hF hScalarPower.
rewrite /extended_positive_power /= real_power_root_cancel // ?ltr0n in hN.
apply: (@total_scalar_lp_finite_equivalence R T mu hm 2 f).2.
exact: (@measurable_real_finite_norm_lp R T mu hm 2 a _ h2 hF hN).
Qed.
End EnergyTestGradient.
