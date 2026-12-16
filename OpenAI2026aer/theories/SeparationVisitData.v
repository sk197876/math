(** OpenAI (2026), Proposition 4.3. The five terms of
    the signed average and the local scalar comparison. *)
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
  GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation SeparationChartData NearHitRates GaussianTail GaussianDivergence SeparationReach SeparationScalarAverage.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisitData.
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

Variables (C p t s h A B : R).
Local Notation action := (@aer_contact_combination R Z (place N) (place H)
  (place P) (place Q) (place F) q C (J t)).

(** Source for [aer_separation_visit_action]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. All four
    projected averages use the same test. *)
Lemma aer_separation_visit_action :
  2*M s-R0 P s-C*R0 Q s+J t*R0 F s = action (w s).
Proof.
have [me pe qe fe] := @aer_separation_chart_data R n x r a N H P Q F q
  rp ap mn rn mh rh mp pr mq rq mf rf y f cf off s.
by rewrite /aer_contact_combination me pe qe fe.
Qed.

(** Source for [aer_separation_visit_scalar]: blueprint
    eq:ct:nearhit-scalar. Sum the scalar comparisons on
    the mesh and bound the Gaussian tail separately. *)
Theorem aer_separation_visit_scalar :
  0 < s -> 1 <= t -> 0 < h -> 20*h*(1+t) <= s -> t*s+s <= r ->
  mdist (@aer_contact_midpoint R n l) y <= r ->
  (forall z, mdist (y-d) z <= r -> f z = 1) -> 0 <= A ->
  (forall z, mdist y z <= t*s -> (mu (cb z (20*h)%R) <= B%:E)%E) ->
  (forall z, mdist x z <= 2*r ->
    (b (cb z (20*h)%R) <= B%:E)%E ->
    (b (cb z h) <= A%:E * (a%:E * energy (cb z (20*h)%R)))%E) ->
  I (fun _ => 1)*aer_gaussian_tail n (t*s) s <= p ->
  I (w s) <= A*c*(K*E 1)*(R0 P s+R0 Q s)+p.
Proof.
move=> sp t1 hp small guard close inner an mass scalar tail.
have [_ pe qe _] := @aer_separation_chart_data R n x r a N H P Q F q
  rp ap mn rn mh rh mp pr mq rq mf rf y f cf off s.
have compare := @aer_separation_scalar_average R n x r a rp ap rho P Q
  (aer_total_measure tv) (aer_total_radon tv) mp pr mq rq
  y s t h A B f sp t1 hp small guard close cf fr inner an mass scalar.
rewrite -pe -qe; exact (le_trans compare (lerD (lexx _) tail)).
Qed.
End SeparationVisitData.
