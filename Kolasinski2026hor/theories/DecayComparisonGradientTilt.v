(** Kolasiński, Lemma 9.12. At radius 32s, 8.2(t) bounds the
    quadratic energy of the comparison boundary data. Express that
    bound using the tilt at radius 256s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanLebesgueDimensions
  MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm NormDifferentialUP RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement MultilayerStatements.
From MK2 Require Import Section8LemmaSetting Section8HoleEstimate Section8Lemma DecayComparisonGradientEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGradientTilt.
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

Theorem mk2_9_12_gradient_energy_from_approximation
    (Gamma Lambda delta gamma r s tau : R) (h : \bar R) :
  0 < s -> 32*s <= r/2 -> 0 <= tau ->
  @mk2_8_2_t_conclusion R k l Gamma Q Lambda delta gamma r h T p U V f g ->
  let X0 := @mk2_8_2_X R k l (local_varifold_weight V) p
    (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
      (@allard_local_total_first_variation R n k U V) (menne_local_tilt T V)
      (menne_cylinder T 0 r h) r gamma) Q in
  @mk2_8_2_s_hypotheses R k l Q Lambda delta r T (local_varifold_weight V) X0 f ->
  (mk2_8_2_Xi T V (64*s) <= ((real_power (256*s) (k%:R/2)*tau)^+2)%:E)%E ->
  let mu := measure_restrict Leb (@metric_open_ball R (X k) 0 (32*s)) in
  forall Dg : X k -> Hom (E k) (E l),
    measure_almost_everywhere mu [set x | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
    total_scalar_lp mu (2:R)%:E (fun x => NH (Dg x)) ->
    finite_total_scalar_lp_norm mu (2:R)%:E (fun x => NH (Dg x)) <= Gamma*real_power (256*s) (k%:R/2)*tau.
Proof.
move=> s0 range tau0 [Gamma1 gradient] X0 hypotheses Xi_bound mu Dg differential lp.
have at_scale : 0 < 32*s <= r/2 by rewrite range mulr_gt0 ?ltr0n.
have power0 : 0 <= real_power (256*s) (k%:R/2) := real_power_nonnegative _ _.
have scaled0 : 0 <= Gamma*real_power (256*s) (k%:R/2)*tau.
  exact: mulr_ge0 (mulr_ge0 (le_trans ler01 Gamma1) power0) tau0.
apply: (@mk2_9_12_gradient_energy_from_8_2 R k l (32*s) g Dg _ scaled0 differential lp).
have bound := gradient hypotheses (32*s) at_scale.
have double_scale : 2*(32*s) = 64*s by ring.
rewrite double_scale in bound.
apply: le_trans bound _.
have Gamma2 : (0 <= (Gamma^+2)%:E)%E by rewrite lee_fin sqr_ge0.
apply: le_trans (lee_wpmul2l Gamma2 Xi_bound) _.
by rewrite -EFinM lee_fin -exprMn mulrA.
Qed.

End DecayComparisonGradientTilt.
