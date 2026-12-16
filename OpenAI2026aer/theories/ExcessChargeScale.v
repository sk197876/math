(** OpenAI (2026), Lemma 5.2.
    Two bounds on the periodised charge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ExcessChargeCurve.
From Federer Require Import RealDerivativeContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessChargeScale.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation avg l := (@aer_contact_average R n (G l)).
Local Notation finite := (@aer_contact_finite_measure R V).

(** Source for [aer_excess_charge_scale]: blueprint eq:ex:future.
    The estimate by the total mass need only hold
    on the interval preceding the original roof. *)
Theorem aer_excess_charge_scale :
    exists N : R, 0 < N /\
    forall (l v rho T a0 : R) (mu : set X -> \bar R) (x : X),
    let F := fun s => avg l mu (x,s) in
    let W := fun t => E t^+2*F (E t) in
    let path := fun t => L v <= t <= L rho in
    0 < v -> v <= rho -> rho <= l -> finite mu ->
    fine (mu setT) <= E (-T) ->
    F v = E (-a0) -> (forall s, v <= s <= rho -> F s <= E (-a0)) ->
    [ /\ continuous (W : line -> line),
      W (L v) = E (2*L v-a0),
      forall t, path t -> W t <= E (2*t-a0) &
      forall t, path t -> W t <= E (2*t-T-n%:R*t+N) ].
Proof.
have [N [np bound]] := @aer_contact_uniform_average R n.
exists N; split=> // l v rho T a0 mu x F W path vp vr rl fm mass hit high.
have rp := lt_le_trans vp vr.
have lp := lt_le_trans rp rl.
have nm := fine_ge0 (measure_nonnegative (aer_contact_is_measure fm) setT).
have room t (it : path t) : v <= E t <= rho.
  by rewrite -[v in v <= E t](real_exponential_logarithm laws vp)
    -[rho in E t <= rho](real_exponential_logarithm laws rp)
    !real_exponential_order.
have eqn t : E (2*t-a0) = E t^+2*E (-a0).
  by rewrite expr2 -!(real_exponential_add laws); congr (E _); ring.
split.
- exact (@aer_excess_charge_curve R n l mu x lp fm).
- by rewrite /W eqn (real_exponential_logarithm laws vp) hit.
- by move=> t it; rewrite eqn; exact (ler_wpM2l (sqr_ge0 _) (high _ (room _ it))).
move=> t it.
have sp := real_exponential_positive laws t.
have sl := le_trans (andP (room t it)).2 rl.
have pn : 0 <= (E t^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have hi : N <= E N by have := real_exponential_tangent laws N; lra.
have le := ler_pM (mulr_ge0 pn (ltW np)) nm (ler_wpM2l pn hi) mass.
apply: (le_trans (ler_wpM2l (sqr_ge0 _) (le_trans (bound l (E t) mu x sp sl fm) le))).
rewrite -real_exponential_natural_multiple -real_exponential_negative_inverse
  expr2 -!(real_exponential_add laws) real_exponential_order.
by lra.
Qed.
End ExcessChargeScale.
