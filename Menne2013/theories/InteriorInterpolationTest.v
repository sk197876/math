(** Menne (2013), Lemma 3.6, p. 725. Use a scalar test equal
    to one on the half-ball to control the average of a weak
    derivative in the lower-order estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import EuclideanInnerProduct GrassmannAbbreviations EuclideanLebesgueDimensions
  EuclideanBallVolume Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassHigherRestriction
  NormDifferentialLocal NormClassZeroTopology NormDifferentialDirectional
  FiniteCoordinates SphereIntegralParametric
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormRegularity NormClassOneUP
  CompactSupportFunctionUP SmoothCompactSet SmoothTestCompactRepresentation SmoothTestRepresentation SmoothTestEvaluation
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EllipticRadiusCutoff EuclideanDistributionMeasureContext ScalarNormExtendedEmbedding
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability SobolevTaylorMeasurability
  BorelFunctionBasic TopologicalBorel BorelRegularMeasureUP BorelRegularRestriction RealMetricBackground MetricClosedBalls SummableRealFunctionUP RealTotalCharacteristicBounds.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest
  PotentialMorreyMollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorInterpolationTest.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variables (a : T) (r : R).
Local Notation B t := [set x : T | NX (x-a) < t].
Local Notation U := (B r).
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ez := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).

Theorem menne_3_6_interior_interpolation_test :
  0 < r ->
  exists (theta : ST) t,
    (forall x, 0 <= sv theta x <= 1) /\
    (forall i x, U x -> `|diff i theta x| <= (r/4)^-1) /\
    is_measure_integral mu (real_total_integrand (sv theta)) t%:E /\
    @euclidean_unit_ball_volume R m*(r/2)^+m <= t.
Proof.
move=> hr.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have hr4 : 0 < r/4 by rewrite divr_gt0 ?ltr0n.
have hGap : r/4 < r-r/2 by lra.
have [phi [L [hClass [hBounds [hOne [hK [hKU [hL0 [hL hDer]]]]]]]]] :=
  @elliptic_radius_cutoff_exists R m a (r/2) r (r/4) hr2 hr4 hGap.
pose K := @real_function_support R XT phi.
have hOff x : ~ K x -> phi x=0.
  exact: (@real_function_zero_off_support R XT phi x).
pose comp := @Build_smooth_compact_set R X NX GX U K hKU hK.
have hUClass : norm_class_all_orders GX GS U phi.
  move=> j.
  exact: (@norm_class_higher_open_restriction R X R^o NX NS GX GS Z ez ZN hZ
    setT U phi j (fun _ _ => Logic.I) hU (hClass j)).
have [theta hTheta] := @smooth_test_represents_compact_function R X R^o NX NS GX GS U DS ev hS comp phi hUClass hOff.
have hV : sv theta=phi.
  apply: funext=> x; case: (pselect (U x))=> hx; first exact: hTheta.
  change (smooth_test_value hS theta x=phi x).
  by rewrite (smooth_test_value_outside hS theta hx) (hOff x (fun h => hx (hKU x h))).
have [P hP] := (@norm_class_firstP R X R^o NX NS GX GS setT phi).1 (hClass 1%N).
have hCoord i x : U x -> `|diff i theta x| <= (r/4)^-1.
  move=> hx.
  have hP0 := @norm_class_one_differential R X R^o NX NS setT phi P hP x Logic.I.
  have hP1 := @norm_differential_restrict R X R^o NX NS setT U phi x (P x)
    (fun _ _ => Logic.I) (@gt_ball_norm_domain_interior R m a r x hx) hP0.
  have hP2 : has_norm_differential NX NS U (sv theta) x (P x) by rewrite hV.
  rewrite (@gt_7_22_first_test_derivative R m U hU theta i x (P x) hx hP2).
  have h := hDer x (P x) hP0 (ex i).
  rewrite coordinate_basis_inner_norm mulr1 in h.
  exact: le_trans h (ltW hL).
pose mass t := @euclidean_unit_ball_volume R m*t^+m.
have hMass : mu setT=(mass r)%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hPCont : continuous (fun x : T => (phi x : real_line_metric R)).
  move=> x.
  have h1 := @euclidean_distribution_inner_to_norm R m x.
  have h2 := @norm_class_zero_continuous_at R X R^o NX NS GX GS setT phi x (norm_class_one_zero hP) Logic.I.
  have h3 := @scalar_norm_real_identity_continuous R (phi x).
  exact: continuous_comp h1 (continuous_comp h2 h3).
have hUOpen : open U.
  have e : U = [set x : T | mdist a x < r].
    by apply/seteqP; split=> x /=; rewrite inner_metric_distanceE -opprB inner_normN.
  by rewrite e; exact: metric_open_ball_open.
have hReg := borel_regular_restrict_borel hLeb (euclidean_lebesgue_borel_regular R m) (open_borel_set hUOpen).
have hMeas := @sobolev_borel_scalar_integrand_measurable R T mu hm
  (borel_regular_borel_measurable hm hReg) phi (continuous_borel_function hPCont).
have hOne0 := @finite_measure_constant_integral R T mu hm (mass r) 1 hMass.
rewrite mul1r in hOne0.
have hOneI : is_measure_integral mu (real_total_integrand (fun _ : T => 1)) (mass r)%:E.
  apply: (measure_integral_graph_equivalent _ hOne0)=> x y.
  by rewrite real_total_integrand_graph.
have [t [ht hT]] := @real_total_dominated_integral R T mu hm phi (fun _ => 1) (mass r) hMeas hOneI
  (fun x => ltac:(have /andP[h0 h1] := hBounds x; by rewrite ger0_norm)).
exists theta,t; split; first by rewrite hV.
split; first exact hCoord.
split; first by rewrite hV.
have hHalf : B (r/2) `<=` U by move=> x hx; apply: lt_le_trans hx _; lra.
have hMeas2 := @measure_restrict_measurable R T Leb U (B (r/2)) (@gt_ball_lebesgue_measurable R m a (r/2)).
have hLevel (x : T) : B (r/2) x -> 1 <= phi x.
  move=> hx.
  change (is_true (NX (x-a) < r/2)) in hx.
  by rewrite (hOne x (ltW hx)).
have hLower := @real_total_integral_level_lower_bound R T mu hm (B (r/2)) phi t%:E 1 hMeas2
  ltr01 ht (fun x => (andP (hBounds x)).1)
  hLevel.
rewrite mul1e /measure_restrict setIidr ?hHalf // in hLower.
have e : B (r/2) = [set x : T | `|x-a| < r/2] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
by rewrite e euclidean_ball_measure ?lee_fin in hLower.
Qed.
End InteriorInterpolationTest.
