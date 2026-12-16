(** Kolasiński, Lemma 10.13(1). The square height bound gives
    Santilli's approximate set model at every order (k, alpha),
    with 0 < alpha < 1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  GrassmannSubspaces ModuleQuotient SubspaceCarrier InnerProductRestriction NormDifferentialUP PolynomialFunctions PolynomialRepresentations
  CoveringFamilyUP MetricClosedBalls HausdorffMeasure EuclideanBallVolume RealPower RealPowerNaturalHausdorff
  MeasureUP MeasureBasic MeasureSubsetIntegral PositiveRadiusLimits PositiveRadiusLimitBounds SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import ComparisonDyadicBadHeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicSetModel.
Variables (R : realType) (n m k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable T : projection_grassmann R n m.
Hypothesis dim : (m <= n)%N.
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hQ := (orthogonal_projector_perp_is_orthogonal_projector dim hS).
Local Notation U := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hQ)).
Local Notation V := (subspace_space U).
Local Notation Z := (subspace_space W).
Local Notation NV := (inner_norm (restricted_inner_productP IP U)).
Local Notation NZ := (inner_norm (restricted_inner_productP IP W)).
Variable P : PolynomialFunction V Z.
Variables (A : set X) (d : X -> R) (C rho : R).
Local Notation cut r := (A `&` metric_closed_ball (0:X) r).
Local Notation dist := (@santilli_3_8_graph_distance R n m T dim P).
Local Notation ratio := (@santilli_3_8_bad_ratio R n m T dim A P).

Theorem mk2_10_13_comparison_approximate_set_model (alpha : R) :
  0 < alpha < 1 -> 0 < rho -> 0 <= C ->
  (polynomial_degree P <= k)%N -> P 0 = 0 -> has_norm_differential NV NZ setT P 0 0 ->
  @santilli_3_8_cylinder_mass R n m T A ->
  (forall z, 0 <= d z) -> (forall z, A z -> (dist z <= (d z)%:E)%E) ->
  (forall r, 0 < r < rho -> measure_measurable H (cut r) /\ exists w : R,
    is_measure_subset_integral H (cut r) (real_total_integrand (fun z => (d z)^+2)) w%:E /\
    w <= C*r^+(m+2*k.+1)) ->
  @santilli_3_8_candidate R n m T dim A 0 k alpha P.
Proof.
move=> /andP[alpha0 alpha1] rho0 C0 degree P0 dP cylinder d0 geometry height.
have measure_H := @hausdorff_measure_is_measure R X m.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have tails beta lambda (threshold : R -> R) : beta < k.+1%:R -> 0 < lambda ->
    (forall r, 0 < r -> threshold r = lambda*real_power r beta) ->
    @santilli_3_8_zero_bad_ratio R n m T dim A P threshold.
  move=> beta_lt lambda0 thresholdE.
  pose rfun := ratio threshold.
  have lower0 : (0 <= positive_radius_lower_limit rfun)%E.
    apply: positive_radius_lower_nonnegative=> r r0.
    rewrite /rfun /santilli_3_8_bad_ratio; apply: mule_ge0; first exact: measure_nonnegative measure_H _.
    by rewrite inve_ge0 lee_fin mulr_ge0 ?exprn_ge0 ?ltW.
  have at_most c : 0 < c -> (positive_radius_upper_limit rfun <= c%:E)%E.
    move=> c0.
    have [delta [delta0 small]] := @mk2_10_13_comparison_bad_height_decay R X H
      (fun r => cut r) d m k C rho beta lambda (c*omega) measure_H rho0 C0 lambda0
      (mulr_gt0 c0 omega0) beta_lt d0 height.
    apply: (@positive_radius_upper_eventual_bound R rfun c%:E delta delta0)=> r r_range.
    have /andP[r0 _] := r_range.
    have denominator : 0 < omega*r^+m by rewrite mulr_gt0 ?exprn_gt0.
    rewrite /rfun /santilli_3_8_bad_ratio (thresholdE r r0) inver (gt_eqF denominator)
      (lee_pdivrMr _ _ denominator) -EFinM.
    have inclusion : (cut r `&` [set z : X | ((lambda*real_power r beta)%:E < dist z)%E])
        `<=` (cut r `&` [set z : X | (lambda*real_power r beta < d z)%R]).
      move=> z [[Az Bz] high]; split; first by split.
      by move: (lt_le_trans high (geometry z Az)); rewrite lte_fin.
    have numeric : c*(omega*r^+m) = (c*omega)*r^+m by ring.
    rewrite numeric; exact: le_trans (@measure_mono R X H measure_H _ _ inclusion) (small r r_range).
  have upper0 : (positive_radius_upper_limit rfun <= 0)%E.
    case limit_E: (positive_radius_upper_limit rfun)=> [v| |] //.
    - rewrite lee_fin leNgt; apply/negP=> positive.
      have half0 : 0 < v/2 by rewrite divr_gt0 ?ltr0n.
      have contradiction := at_most (v/2) half0.
      rewrite limit_E lee_fin in contradiction.
      lra.
    by have cap := at_most 1 ltr01; rewrite limit_E in cap.
  have ordered := positive_radius_limits_ordered rfun.
  split; apply/eqP; rewrite eq_le.
  - by rewrite upper0 (le_trans lower0 ordered).
  by rewrite lower0 (le_trans ordered upper0).
have shift : (fun x : X => x-(0:E)) @` A = A.
  under eq_fun do rewrite subr0.
  exact: image_id.
rewrite /santilli_3_8_candidate shift.
split=> //; split.
- move=> epsilon epsilon0.
  have order : (k%:R : R) < k.+1%:R by rewrite ltr_nat.
  apply: (tails _ _ _ order epsilon0)=> r r0.
  by rewrite real_power_natural_exponent ?ltW.
move=> _; exists 1; split; first exact: ler01.
have order : k%:R+alpha < k.+1%:R.
  have succ : (k.+1%:R : R) = k%:R+1 by rewrite -addn1 natrD natr1.
  by rewrite succ ltrD2l.
by apply: (tails (k%:R+alpha) 1 _ order ltr01).
Qed.

End ComparisonDyadicSetModel.
