(** Menne (2012), proof of Lemma 6.1 for smooth scalar maps
    and output exponent two. This is the smooth estimate used
    before the limit yielding the weak derivative case. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring pseudometric_normed_Zmodule num_normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerConvex Hom
  RealMetricBackground RealNormUP NormMetric HilbertFormCompactness EuclideanDistributionMeasureContext
  RealPower EuclideanLebesgueDimensions EuclideanBallVolume EuclideanLebesgueBoxes BorelFunctionUP BorelFunctionBasic
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralGraphEquivalence MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP NormClassOneUP NormClassZeroTopology LocalUniquenessExample
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FiniteLpLowerLimitFiniteness TotalScalarPairing TotalScalarMeasurability
  ExtendedPositivePower FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialMeanMeasurableSubset.
From ONeil1963 Require Import OrderOneSquareIntegralConstant.
From Menne2012 Require Import InterpolationStrongPotential InterpolationSquareIntegralNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationSmoothStrongMean.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (u : X -> R^o) (Du : X -> Hom (R_n R m) R^o) (f : X -> real_line_metric R).
Variables (diam volume_U volume_A mass_A p : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation average := (measure_restrict Leb A).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation c := (diam^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation C := (2*K*(p/(p-1))).
Local Notation cap B := (real_power 2 p*(real_power K p*(real_power (p/(p-1)) p*B))).
Local Notation deviation x := (`|u x-mass_A/volume_A|).
Local Notation square := (fun x : X => (deviation x)^+2).
Local Notation int f := (real_total_integrand f).
Local Notation power f p := (fun x => real_power `|f x| p).

Theorem menne_6_1_smooth_strong_mean (M L1 B : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < diam -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> N (y-x) <= diam) ->
  is_norm_class_one_field N abs setT u Du ->
  is_borel_function f -> (forall y, 0 <= f y) -> (forall y, U y -> f y <= M) ->
  (forall y z, U y -> `|Du y z| <= f y*N z) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral average (int u) mass_A%:E ->
  0 <= M -> is_borel_function (square : X -> real_line_metric R) ->
  is_measure_integral mu (int f) L1%:E -> is_measure_integral mu (int (power f p)) B%:E ->
  exists w : R, is_measure_integral mu (int square) w%:E /\
    0 <= w /\ w <= c^+2*(real_power (real_power ((p/2)*cap B) p^-1) (2-p) * cap B).
Proof.
move=> dim p1 p2 exp diam0 volume0 open_U convex measured_A inside diameter smooth borel_f
  f0 upper derivative area_A area_U mean M0 borel_square integral_f integral_power.
have finite_U : (Leb U < +oo)%E by move: area_U; rewrite /measure_restrict setIT=> ->; exact: ltry.
have m0 : (0 < m)%N := ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
have c0 : 0 <= c by rewrite /c divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
apply: (@menne_6_1_strong_mean_potential R m U f (fun x => deviation x) c p M L1 B
  dim p1 p2 exp open_U finite_U c0 M0 borel_f f0 upper (fun x => normr_ge0 _) borel_square integral_f integral_power).
move=> x w Ux _ potential.
exact: (@gt_7_16_measurable_subset_mean_potential R m U A x diam u Du f volume_A volume_U mass_A w M
  m0 diam0 volume0 open_U convex Ux measured_A inside (fun y Uy => diameter x y Ux Uy)
  smooth borel_f f0 upper derivative area_A area_U mean potential).
Qed.

Theorem menne_6_1_smooth_strong_mean_norm (M : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < diam -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> N (y-x) <= diam) ->
  is_norm_class_one_field N abs setT u Du ->
  is_borel_function f -> (forall y, 0 <= f y <= M) ->
  (forall y z, U y -> `|Du y z| <= f y*N z) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral average (int u) mass_A%:E ->
  total_scalar_lp mu (1:R)%:E f -> total_scalar_lp mu p%:E f ->
  total_scalar_lp mu (2:R)%:E (fun x => u x-mass_A/volume_A) /\
    finite_total_scalar_lp_norm mu (2:R)%:E (fun x => u x-mass_A/volume_A) <=
      c*C*finite_total_scalar_lp_norm mu p%:E f.
Proof.
move=> dim p1 p2 exp diam0 volume0 open_U convex measured_A inside diameter smooth borel_f
  bounded derivative area_A area_U mean Lf Lp.
pose dev := (fun x : X => (u x-mass_A/volume_A : real_line_metric R)).
have measure_mu := measure_restrict_is_measure LM U.
have f0 y := (andP (bounded y)).1.
have M0 : 0 <= M := le_trans (f0 0) (andP (bounded 0)).2.
have p0 := lt_trans ltr01 p1.
have dm0 : (0:R) < m%:R by rewrite ltr0n; exact: ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
have q_gap : 0 < 1-q.
  by rewrite subr_gt0 ltr_pdivrMr // mul1r ltrBlDl ltrDr ltr01.
have K0 : 0 <= K by apply: mulr_ge0 (real_power_nonnegative _ _) _; rewrite invr_ge0 ltW.
have ratio0 : 0 <= p/(p-1) by apply: divr_ge0 (ltW p0) _; rewrite subr_ge0 ltW.
have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 2) K0) ratio0.
have c0 : 0 <= c by rewrite /c divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
pose b := finite_total_scalar_lp_norm mu p%:E f.
have b0 : 0 <= b := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu p%:E) Lp.
have input := @nonnegative_total_lp_power_integral R X mu measure_mu p f Lp f0.
have int_p : is_measure_integral mu (int (power f p)) (real_power b p)%:E.
  apply: (measure_integral_graph_equivalent _ input)=> x z.
  rewrite real_total_integrand_graph (ger0_norm (f0 x)).
  change ((real_power (f x) p)%:E = z <-> extended_positive_power (f x)%:E p = z).
  by [].
have int_one := @total_scalar_lone_absolute_integral R X mu measure_mu f Lf.
have absolute : (fun x : X => `|f x|) = f by apply: funext=> x; rewrite ger0_norm.
rewrite absolute in int_one.
have cont_u : continuous (u : X -> real_line_metric R).
  move=> x.
  have local := @norm_class_zero_continuous_at R (R_n R m) R^o N abs
    (inner_norm_real_norm IP) (scalar_absolute_value_norm R) setT u x (norm_class_one_zero smooth) I.
  apply: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)).
  exact: (continuous_comp local (@scalar_norm_to_line_continuous R (u x))).
have cont_dev : continuous dev.
  move=> x.
  exact: (@continuousB R R^o X u (fun _ => mass_A/volume_A) x
    (cont_u x) (@cst_continuous X R^o (mass_A/volume_A) x)).
have squares : square = (fun x => (dev x)^+2).
  by apply: funext=> x; rewrite -normrX ger0_norm ?sqr_ge0.
have borel_square : is_borel_function (square : X -> real_line_metric R).
  have square_product : square = (fun x : X => dev x*dev x).
    by rewrite squares; apply: funext=> x; rewrite expr2.
  rewrite square_product; apply: continuous_borel_function=> x.
  exact: (@continuousM R X dev dev x (cont_dev x) (cont_dev x)).
have borel_dev := continuous_borel_function cont_dev.
have measurable_dev : @is_measure_measurable_function R X
    (real_norm_metric_space (scalar_absolute_value_norm R)) mu (total_scalar_function dev).
  apply: (@real_total_scalar_measurable R X mu measure_mu dev).
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true measure_mu.
  move=> B open_B; rewrite partial_function_total_preimage.
  exact: measure_restrict_measurable _ (euclidean_borel_measurable (borel_dev B open_B)).
have [w [int_w [w0 w_le]]] := menne_6_1_smooth_strong_mean dim p1 p2 exp diam0 volume0 open_U convex measured_A
  inside diameter smooth borel_f f0 (fun y _ => (andP (bounded y)).2) derivative area_A area_U mean M0
  borel_square int_one int_p.
rewrite squares in int_w.
apply: (@menne_6_1_ltwo_from_square_bound R X mu dev w c C b p measure_mu measurable_dev w0 c0 C0 b0 p0 int_w).
exact: le_trans w_le (ler_wpM2l (sqr_ge0 c)
  (@oneil_2_6_square_integral_constant R p K (real_power b p) p1 p2 K0 (real_power_nonnegative _ _))).
Qed.

End InterpolationSmoothStrongMean.
