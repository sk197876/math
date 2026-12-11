(** Allard (1972), proof of 5.1(1), p. 445.
    A smooth scalar profile constant near zero gives
    a smooth compactly supported radial test field.
    The nonzero region uses the smooth norm and the
    region about zero uses the linear field there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential HilbertFormCompactness
  InnerNormalizationSmooth RealMetricBackground CompactSupportFunctionUP MeasureUP
  RadonMeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  Hom TensorUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormRegularity NormRegularityLocal NormRegularityOperations NormRegularityBilinear
  NormOpenDomainLaws NormMetric RealNormUP ScalarNormExtendedEmbedding.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardHomInnerProduct
  AllardFirstVariation AllardFirstVariationFunctional AllardRadialTestDivergence
  AllardRadialCumulativeMeasures AllardRadialVariationCumulative AllardRadialStieltjesIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialSmoothTest.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation Id := (hom_of_linear (linear_id E)).

Theorem allard_radial_test_field_from_profile (theta theta' : R^o -> R^o) (r : R) :
  0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
  norm_class_all_orders hAbs hAbs setT theta ->
  @compactly_supported_continuous_functions R (real_line_metric R) theta ->
  (forall t, has_norm_differential abs abs setT theta t (scalar_coefficient_linear_map (theta' t))) ->
  exists Dg : E -> Hom E E,
    is_first_variation_test_field setT (fun y => (theta (N y) : R) *: y) Dg.
Proof.
move=> positive_r constant_theta smooth_theta compact_theta differential_theta.
pose g : E -> E := fun y => (theta (N y) : R) *: y.
pose nz : set E := [set y | y != 0].
pose near_zero : set E := [set y | N y < r].
have inside_nz y : nz y -> norm_domain_interior N nz y.
  move=> hy; exists (N y); split.
  - change (is_true (y != 0)) in hy.
    by rewrite inner_norm_gt0.
  - move=> z hz; apply/eqP=> zero_yz.
    have eq_z : z = -y.
      by have h := congr1 (fun t => -y+t) zero_yz; rewrite addrA addNr add0r addr0 in h.
    by move: hz; rewrite eq_z inner_normN ltxx.
have inside_zero y : near_zero y -> norm_domain_interior N near_zero y.
  move=> hy; exists (r-N y); split; first by rewrite subr_gt0.
  move=> z hz; change (N (y+z) < r).
  apply: le_lt_trans (inner_norm_triangle P y z) _.
  lra.
have bound_Id : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite hom_of_linearE mul1r.
have smooth_nz k : norm_class hN hN nz g k.
  have identity_nz := @norm_class_linear R E E N N hN hN nz Id k inside_nz bound_Id.
  have norm_nz : norm_class hN hAbs nz (fun x : E => N x) k.
    exact: (@inner_norm_nonzero_norm_class R E E N hN _ P nz (fun x => x) k identity_nz
      (fun x hx => hx)).
  have comp := @norm_class_composition R E R^o R^o N abs abs hN hAbs hAbs nz setT
    (fun x => N x) theta k norm_nz (smooth_theta k).
  have comp_on_nz : norm_class hN hAbs nz (fun x => theta (N x)) k.
    apply: (@norm_class_open_restriction R E R^o N abs hN hAbs _ nz _ k _ inside_nz comp).
    by move=> x hx; split.
  exact: (@norm_class_scalar_product R E E N N hN hN nz _ _ k comp_on_nz identity_nz).
have smooth_g : norm_class_all_orders hN hN setT g.
  move=> k; apply: (@norm_class_local_representatives R E E N N hN hN setT g k)=> x _.
  case: (eqVneq x 0)=> [->|nx].
  - exists near_zero, (fun y => (theta 0 : R) *: y); split.
    + by change (is_true (N 0 < r)); rewrite inner_norm0.
    split; first by [].
    split.
    + apply: (@norm_class_scale R E E N N hN hN near_zero (fun y => y) (theta 0 : R) k).
      exact: (@norm_class_linear R E E N N hN hN near_zero Id k inside_zero bound_Id).
    + by move=> y hy; rewrite /g constant_theta // inner_norm_nonnegative.
  - by exists nz, g; split=> //; split=> //; split=> //; exact: smooth_nz.
pose Dg x := if x == 0 then (theta 0 : R) *: Id else
  (theta (N x) : R) *: Id + (theta' (N x) : R) *: rank_one_map (inner_norm_gradient P x) x.
have actual x : has_norm_differential N N setT g x (Dg x).
  case: (eqVneq x 0)=> [->|nonzero].
  - rewrite /Dg eqxx; exact: allard_radial_test_differential_origin positive_r constant_theta.
  - have h := @allard_radial_test_differential R n theta x _ nonzero (differential_theta (N x)).
    have one : scalar_coefficient_linear_map (theta' (N x)) (1 : R^o) = theta' (N x).
      by change ((1 : R) * theta' (N x) = theta' (N x)); rewrite mul1r.
    by rewrite one in h; rewrite /Dg (negbTE nonzero).
pose K : set X := @allard_base_radius R n @^-1` real_function_support theta.
have compact_K : compact K := @allard_base_radius_proper R n _ compact_theta.2.
have zero_off_K y : ~ K y -> g y = 0.
  by move=> hy; rewrite /g (real_function_zero_off_support hy) scale0r.
exists Dg; exact: (test_field_intro smooth_g actual compact_K zero_off_K).
Qed.

End AllardRadialSmoothTest.

Section AllardRadialConstantProfileIdentity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).

Theorem allard_radial_constant_profile_identity (V : set GB -> \bar R) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  exists eta : E -> E,
    [ /\ forall x, N (eta x) <= 1,
      (forall v, is_measure_measurable_function (total_first_variation V)
        (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))),
      allard_radial_polar_representation V eta &
      forall (theta theta' : R^o -> R^o) (r : R),
        0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
        norm_class_all_orders hAbs hAbs setT theta ->
        (forall t, has_norm_differential abs abs setT theta t
          (scalar_coefficient_linear_map (theta' t))) ->
        KC theta -> KC theta' -> KC (fun t => t * theta' t + k%:R * theta t) ->
        radon_value (allard_radial_mass_measure V) (fun t => t * theta' t + k%:R * theta t) -
        radon_value (allard_radial_normal_measure V) theta' =
        radon_value (allard_radial_positive_variation_measure eta (total_first_variation V)) theta -
        radon_value (allard_radial_negative_variation_measure eta (total_first_variation V)) theta ].
Proof.
move=> is_V radon_variation.
have [eta [bound_eta measurable_eta represents radial_identity]] := allard_radial_stieltjes_identity is_V radon_variation.
exists eta; split; [exact bound_eta | exact measurable_eta | exact represents |].
move=> theta theta' r positive_r constant_theta smooth_theta differential_theta
  compact_theta compact_theta' compact_scale.
have [Dg test_g] := @allard_radial_test_field_from_profile R n theta theta' r
  positive_r constant_theta smooth_theta compact_theta differential_theta.
exact: (radial_identity theta theta' Dg r positive_r constant_theta differential_theta
  test_g compact_theta compact_theta' compact_scale).
Qed.

End AllardRadialConstantProfileIdentity.
