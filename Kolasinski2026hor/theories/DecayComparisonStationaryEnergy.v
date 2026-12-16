(** Kolasiński, Lemma 9.12. Bind the gradient estimate to the
    actual normalised cylinder tilt of the stationary varifold,
    at the scale used to solve the comparison equation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  EuclideanHomInnerCharts MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP EuclideanLebesgueDimensions TotalScalarLpUP TotalScalarLpFiniteSeminorm
  MeasurePushforward MeasureDensity ContinuousRadonDensity RealPower NormDifferentialUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate
  HeightCylinderGeometry DecayExcess DecayApproximationSetup DecayComparisonTiltScale DecayComparisonGradientTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryGradientEnergy.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)).
Variables (f : E k -> QQ) (g : E k -> E l).
Local Notation C t := (@mk2_closed_cylinder R n k T (0%R:X n) t t).
Local Notation B t := (@metric_closed_ball R (X n) (0%R:X n) t).
Local Notation tilt := (mk2_squared_tilt T (allard_local_to_ambient V)).

Theorem mk2_9_12_stationary_comparison_gradient_energy (Gamma Lambda delta gamma r s epsilon : R) :
  (2 <= k)%N -> 0 < s -> 256*s < r -> 0 < epsilon -> allard_local_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E -> B (2*r) `<=` U ->
  (forall rho, 0 < rho <= 2*r ->
    (tilt (B rho) <= ((((2:R)^+k*2)^-1*epsilon^+2)*rho^+k)%:E)%E) ->
  @mk2_8_2_t_conclusion R k l Gamma Q Lambda delta gamma r r%:E T p U V f g ->
  let mu := local_varifold_weight V in
  let cyl := menne_cylinder T (0%R:X n) r r%:E in
  let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k U V)
    (menne_local_tilt T V) cyl r gamma in
  let X0 := @mk2_8_2_X R k l mu p (cyl `\` bad) Q in
  @mk2_8_2_s_hypotheses R k l Q Lambda delta r T mu X0 f ->
  let tau := fine (@mk2_9_8_tau R k l U T (0%R:X n) (256*s) V) in
  0 <= tau <= epsilon /\
  let base := measure_restrict Leb (@metric_open_ball R (X k) 0 (32*s)) in
  forall Dg : X k -> Hom (E k) (E l),
    measure_almost_everywhere base [set x | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
    total_scalar_lp base (2:R)%:E (fun x => NH (Dg x)) ->
    finite_total_scalar_lp_norm base (2:R)%:E (fun x => NH (Dg x)) <=
      Gamma*real_power (256*s) (k%:R/2)*tau.
Proof.
move=> dim s0 scale epsilon0 is_V stationary included tilt_bound gradient mu cyl bad X0 holes tau.
have big0 : 0 < 256*s by rewrite mulr_gt0 ?ltr0n.
have doubled0 : 0 < 2*(256*s) by rewrite mulr_gt0 ?ltr0n.
have doubled_range : 0 < 2*(256*s) <= 2*r by rewrite doubled0 (ler_wpM2l (ler0n R 2) (ltW scale)).
have small_tilt := tilt_bound _ doubled_range.
have tau_small := @mk2_9_12_tau_upper R k l U V T (256*s) epsilon big0 epsilon0 is_V small_tilt.
have measure_V := measure_pushforward_is_measure set_val is_V.1.
have measure_tilt : is_measure tilt.
  apply: (@measure_pushforward_is_measure R GB (X n) pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun z => sqr_ge0 _))).
have outer_cylinder : U `&` C (256*s) `<=` B (2*(256*s)).
  move=> z [_ Cz]; exact: (@mk2_9_7_closed_cylinder_enclosing_ball R k l T (256*s) z Cz).
have tilt_finite : (0 <= tilt (U `&` C (256*s)) < +oo)%E.
  rewrite (measure_nonnegative measure_tilt).
  exact: le_lt_trans (le_trans (measure_mono measure_tilt outer_cylinder) small_tilt) (ltry _).
have inner_cylinder : C (192*s) `<=` U.
  move=> z Cz; apply: included.
  have near := @mk2_9_7_closed_cylinder_enclosing_ball R k l T (192*s) z Cz.
  have radius_le : 2*(192*s) <= 2*r by lra.
  exact: le_trans near radius_le.
have [tau0 Xi] := @mk2_9_12_comparison_tilt_scale R k l U V T s dim s0 is_V stationary inner_cylinder tilt_finite.
have comparison_radius : 32*s <= r/2 by lra.
split; first exact: tau_small.
exact: (@mk2_9_12_gradient_energy_from_approximation R k l Q U V T p f g Gamma Lambda delta gamma r s tau
  r%:E s0 comparison_radius tau0 gradient holes Xi).
Qed.

End StationaryGradientEnergy.
