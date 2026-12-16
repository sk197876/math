(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    The initial growth bound for the signed integral on a tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance TubeRates
  BallMass RadialWeights.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  MeasureAlmostUP MeasureAlmostBasic MeasurePushforward HausdorffMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeBallMass.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (var : allard_local_varifold V).
Local Notation nu := (measure_pushforward P mu).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation disk r := [set y : X | s y < r^+2].
Local Notation ball r := (S `&` disk r).
Variables (p : nat) (q : R).
Local Notation values := (aer_tube_values V s rho u tube F p q).

(** Source for [aer_tube_ball_mass]: blueprint in:bootstrap,
    following eq:in:largefrequency. Normalised mass bounds for the
    tube and the reference ball give the required quadratic bound. *)
Theorem aer_tube_ball_mass (w A H0 E0 R0 M J0 M0 B : R) :
  let r := exp (-w) in
  (0 < p)%N -> 0 <= q -> values w A H0 E0 R0 M J0 ->
  (forall y, ball r y -> W y) ->
  (V (base @^-1` (disk r)) <= (M0*r^+m)%:E)%E ->
  (Ha (ball r) <= (B*r^+m)%:E)%E ->
  `|A| <= (M0+q*B)*r^+2.
Proof.
move=> r pp qp [_ _ ia _ _] inW mass vol.
have rp : 0 < r := real_exponential_positive laws _.
have norm : exp (m%:R*w)*r^+m = 1.
  have same := aer_exponential_radius_power m rp.
  rewrite /r (real_logarithm_exponential laws) opprK in same.
  by rewrite same mulVf ?(gt_eqF (exprn_gt0 m rp)).
have mn := measure_pushforward_is_measure P (local_varifold_weight_is_measure var).
apply: (@aer_signed_ball_mass R X nu Ha mn (@hausdorff_measure_is_measure R X m)
  m p (exp (m%:R*w)) r S s pp rp (real_exponential_positive laws (m%:R*w)) norm q A M0 B qp mass vol _ _ ia).
- change (measure_almost_everywhere V [set l | (disk r) (base l) -> 0 <= s (base l)]).
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> l _ _.
  by rewrite (aer_distance_square dist (aer_tube_range tube (set_valP l))
    (aer_distance_domain dist (set_valP l))) sqr_ge0.
move=> y by0; by rewrite (aer_distance_square dist by0.1 (inW _ by0)) sqr_ge0.
Qed.

End TubeBallMass.
