(** OpenAI (2026), Proposition 4.3. The weighted scalar
    estimate at a hit of the envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls StieltjesDistributionFunction.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.

From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness TopologicalBorel
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  MeasureRestriction MeasureScaleIntegral EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume CharacteristicFunctionUP
  CharacteristicFunctionSealed LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import GaussianRadius ConfigurationSum InwardCover
  ContactRoom ContactBorelSource ContactTransfer ContactMeasure ContactIntegrals
  LocalisationBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

From OpenAI2026aer Require Import ContactAction GaussianCutoff GaussianTail
  InwardSignedWeight SeparationCellSum SeparationActionCover.

Section SeparationScalar.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Variables (x : X) (s t l L d : R).
Local Notation line := (real_line_metric R).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation c := (E 1*(1+(4+8*K)+1)).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation B y := (@metric_closed_ball R V y (L* l)).
Local Notation kernel := (@aer_contact_gaussian R m d).
Local Notation F := (@aer_contact_average R m kernel).
Local Notation tail := (@aer_gaussian_tail R m (t*s) s).

Local Notation hit := (@aer_inward_hit R m (L* l)).
Local Notation chi := (@CharacteristicFunction.value R X).
Hypotheses (sp : 0 < s) (lp : 0 < l) (t1 : 1 <= t) (large : 1 <= L)
  (small : L* l*(1+t) <= s).
Variable f : X -> line.
Hypotheses (cf : continuous f) (fr : forall y, 0 <= f y <= 1)
  (on : forall y, mdist x y <= t*s+s -> f y = 1).
Local Notation W := (aer_local_gaussian x s f).

(** Source for [aer_scalar_cell_point]: blueprint
    eq:ct:nearhit-scalar. The enlarged cells lie inside the
    region on which the spatial cut-off is one. *)
Lemma aer_scalar_cell_point (u y : X) :
  mdist x u <= t*s ->
  G u*chi (B u) y <= hit u y * (E 1*W y).
Proof.
move=> centre.
case: (leP (mdist u y) (L* l))=> near; last first.
- have h : ~ B u y by move=> hy; move: near; rewrite ltNge hy.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) h)
    /hit /aer_inward_hit (lt_geF near) mulr0 mul0r.
have h : B u y := near.
have tn := le_trans ler01 t1.
have ln := mulr_ge0 (le_trans ler01 large) (ltW lp).
have scale : 1 <= 1+t by rewrite lerDl.
have inside := le_trans (ler_peMr ln scale) small.
have fy := @on y (le_trans (metric_triangle x u y) (lerD centre (le_trans near inside))).
rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) h)
  /hit /aer_inward_hit near /W /aer_local_gaussian fy mulr1 !mul1r.
have tp := lt_le_trans ltr01 scale.
have le : L* l <= s/(1+t) by rewrite ler_pdivlMr.
have hi := @aer_gaussian_radius_lower R V x s sp t u centre.
exact (@aer_gaussian_comparison R V x s m sp _ _ (le_trans near (le_trans le hi))).1.
Qed.

Variable nu : set X -> \bar R.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Variable q : R.
Hypothesis qi : is_measure_integral nu (real_total_integrand W) q%:E.

(** Source for [aer_scalar_cell_sum]: blueprint
    eq:ct:nearhit-scalar, summation of the local energies
    before removal of the cut-off. *)
Lemma aer_scalar_cell_sum (k : nat) (z : 'I_k -> X) :
  (forall i, mdist x (z i) <= t*s) ->
  (forall y, \sum_i hit (z i) y <= K) ->
  \sum_i G (z i)*fine (nu (B (z i))) <= K*E 1*q.
Proof.
move=> centres count.
have mn := aer_contact_is_measure fn.
have one i := @aer_contact_borel_integral R V nu fn (B (z i))
  (closed_borel_set (@metric_closed_ball_closed R V _ _)).
have all := @aer_integral_finite_sum R X nu mn k
  (fun i y => G (z i)*chi (B (z i)) y) (fun i => G (z i)*fine (nu (B (z i))))
  (fun i => @real_total_integral_scale R X nu mn _ _ (G (z i)) (one i)).
apply: (real_total_integral_le mn all
  (@real_total_integral_scale R X nu mn _ _ (K*E 1) qi))=> y.
apply: (le_trans (y := \sum_i hit (z i) y * (E 1*W y))).
- by apply: ler_sum=> i _; exact (@aer_scalar_cell_point (z i) y (centres i)).
rewrite -mulr_suml -[leRHS]mulrA.
have wn := mulr_ge0 (andP (fr y)).1 (ltW (aer_gaussian_positive x m sp y)).
exact (ler_wpM2r (mulr_ge0 (ltW (real_exponential_positive laws 1)) wn) (count y)).
Qed.

(** Source for [aer_scalar_cell_estimate]: blueprint
    eq:ct:nearhit-scalar. I denotes the integral against the
    positive measure to which the envelope applies. *)
Theorem aer_scalar_cell_estimate (I : (X -> R) -> R) (b C : R) :
  @aer_contact_action R V setT I b -> 0 <= C ->
  (forall z, mdist x z <= t*s -> forall w, aer_inward_signed_weight z l w ->
     I w <= C*fine (nu (B z))) ->
  I W <= C*c*(K*E 1)*q+b*tail.
Proof.
move=> act cn high.
have inside y (dy : mdist x y <= t*s) : f y = 1.
  by apply: on; apply: (le_trans dy); rewrite lerDl ltW.
have [k [z [centres count le]]] := @aer_cell_action_cover R m x s t l L sp lp t1
  large small I b act f C (fun y => fine (nu (B y))) cf fr inside high.
have cp := ltW (@aer_cell_prefactor_positive R m L large).
apply: (le_trans le); rewrite lerD2r -[leRHS]mulrA.
exact (ler_wpM2l (mulr_ge0 cn cp) (@aer_scalar_cell_sum k z centres count)).
Qed.
End SeparationScalar.
