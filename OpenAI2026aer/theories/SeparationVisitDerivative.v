(** OpenAI (2026), Proposition 4.3. The derivative
    inequality on the interval above a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement ContactPlacementTests TotalVariation MassVariation
  ContactMassOrder ContactCombination ContactComponents ContactChart
  ContactAction LocalisationSigned.
From Federer Require Import StieltjesDistributionFunction.
From Federer Require Import DaniellIntegralUP MeasureBinaryAddition.

From OpenAI2026aer Require Import ContactChartComponents ContactChartBalls
  GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation SeparationChartData NearHitRates GaussianTail GaussianDivergence SeparationReach SeparationError.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisitDerivative.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation measure := (set X -> \bar R).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).
Variables N H rho P Q F : measure.
Variable q : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation T := (place tau).

Local Notation V0 := (@radon_value R Z).
Local Notation term mu := (V0 (place mu)).
Hypotheses (rp : 0 < r) (ap : 0 < a).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Hypothesis qp : 0 <= q.
Hypothesis tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho.
Hypothesis far : forall U, (F U <= P U)%E.

Local Notation j := (fun z : Z => (val z : X)).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Local Notation v := (@radon_value R V).
Local Notation signed := (aer_mass_action mn rn mh rh q).
Variables (y : X) (f : X -> line).
Hypotheses (cf : continuous f) (fr : forall u, 0 <= f u <= 1)
  (off : forall u, ~ D u -> f u = 0).
Local Notation gg s := (aer_local_gaussian (y-d) s f).
Local Notation w s := (fun z : Z => weight f (j z)*@aer_gaussian R V y s n (j z)).
Local Notation M s := (a*signed (gg s)).
Local Notation R0 mu s := (a*v mu (gg s)).
Local Notation I := (V0 T).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).
Local Notation J := (@aer_far_coefficient R).
Local Notation cb := (@metric_closed_ball R V).
Local Notation mu := (measure_pushforward j T).
Local Notation b x := ((a%:E * tau x)%E).
Local Notation energy := (fun A => (P A+Q A)%E).
Local Notation K := ((4*((20:R)+1))^+n).
Local Notation c := (E 1*(1+(4+8*K)+1)).
Local Notation G t := (fun z : Z => @aer_gaussian R V y t n (j z)).
Local Notation charge g := (a*(v rho g+v P g+v Q g)).
Local Notation deriv := (@has_real_curve_derivative R).

Variables (t p k gamma C J0 D0 s : R) (eta : X -> R)
  (df : R_n R n -> Hom (R_n R n) R^o).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation z0 := (pow (2*pi) (-(n%:R/2))).
Local Notation W0 := (aer_gaussian_weight (y-d) s).
Local Notation delta := (E (-t)).
Local Notation price := (pow t (-p)/4*(I (G s)+delta)).

(** Source for [aer_separation_visit_derivative]: blueprint
    eq:ct:nearhit-bank. Insert the estimate for the chart
    errors into the first variation identity before using
    the cumulative contact inequality. *)
Theorem aer_separation_visit_derivative :
  1 <= t -> 402 <= L t -> 0 <= C -> 32*C <= L t ->
  0 < k -> (2+p+1)/k <= L t -> 0 <= gamma -> gamma <= E (-(k*t)) ->
  0 <= J0 -> 0 <= D0 -> 16*((C+J0*D0)*z0*5) <= L t ->
  p+1 <= L t -> 4*(2+n%:R+1+1) <= t ->
  r <= 1 -> 0 < s -> delta <= s -> t*s <= r ->
  I (fun _ => 1) <= delta*r^+n*E (2*t) ->
  aer_chart_cutoff (y-d) D r f eta df -> (forall z, eta z <= D0/r) ->
  (forall z, C*gamma*charge (W0 f)+J0*charge (W0 eta) <= z ->
    exists v0, deriv (fun u => u^+2*M u) s v0 /\ s*(2*M s-R0 P s-z) <= v0) ->
  exists v0, deriv (fun u => u^+2*M u) s v0 /\ s*(2*M s-R0 P s-price) <= v0.
Proof.
move=> t1 big cn ct kp high gn small jn dn thick large dt r1 sp low room
  total cut cap identity.
apply: identity.
exact (@aer_separation_error R n x r a rho P Q rp ap (aer_total_measure tv)
  (aer_total_radon tv) mp pr mq rq y s sp t p k gamma C J0 D0 f eta df
  t1 big cn ct kp high gn small jn dn thick large dt r1 low room total cut cap).
Qed.
End SeparationVisitDerivative.
