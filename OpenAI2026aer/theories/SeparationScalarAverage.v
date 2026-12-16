(** OpenAI (2026), Proposition 4.3. Application of
    the scalar estimate at a possible contact. *)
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
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes ContactCombination GaussianTail SeparationTranslation
  SeparationScalarBound SeparationScalarPlacement.

From Federer Require Import RealExponentialUP RealExponentialSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationScalarAverage.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation B := [the metricType R of (@metric_subset R V D)].
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation compact_measure := (set Z -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Hypotheses (rp : 0 < r) (ap : 0 < a).
Variables (rho P Q : measure).
Hypotheses (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation mu := (measure_pushforward j (place tau)).
Local Notation energy := (fun A => (P A+Q A)%E).
Local Notation cb := (@metric_closed_ball R V).
Local Notation I u := (@radon_value R Z (place u)).
Local Notation M := (I tau (fun _ => 1)).
Local Notation E := (@RealExponential.exponential R).
Local Notation K := ((4*((20:R)+1))^+n).
Local Notation c := (E 1*(1+(4+8*K)+1)).

(** Source for [aer_separation_scalar_average]: blueprint
    eq:ct:nearhit-scalar. The cut-off equals one on the
    region covered by the cells. The total mass enters
    only in the error outside that region. *)
Theorem aer_separation_scalar_average (y : X) (s T h C U : R) (f : X -> line) :
  let g := fun z : Z => weight f (j z)*@aer_gaussian R V y s n (j z) in
  0 < s -> 1 <= T -> 0 < h -> 20*h*(1+T) <= s -> T*s+s <= r ->
  mdist centre y <= r -> continuous f ->
  (forall z, 0 <= f z <= 1) -> (forall z, mdist (y-d) z <= r -> f z = 1) ->
  0 <= C ->
  (forall z, mdist y z <= T*s -> (mu (cb z (20*h)%R) <= U%:E)%E) ->
  (forall p, mdist x p <= 2*r ->
    (a%:E * tau (cb p (20*h)%R) <= U%:E)%E ->
    (a%:E * tau (cb p h) <= C%:E * (a%:E * energy (cb p (20*h)%R)))%E) ->
  I tau g <= C*c*(K*E 1)*(I P g+I Q g)+M*aer_gaussian_tail n (T*s) s.
Proof.
move=> g sp t1 hp small guard near cf fr on cn mass estimate.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V S.
have placed := @aer_contact_placed_laws R n x r a rp ap.
have [mt [rt _]] := placed tau (@aer_contact_total_measure R V rho P Q mr mp mq)
  (@aer_contact_total_radon R V rho P Q mr rr mp pr mq rq).
have [mp0 [rp0 _]] := placed P mp pr.
have [mq0 [rq0 _]] := placed Q mq rq.
have cont : continuous (weight f : X -> line).
  have cd : continuous (fun z : X => (z-d : X)).
    apply: (@metric_fixed_lipschitz_continuous R V V _ 1 ler01)=> u v.
    by rewrite aer_contact_shift_distance mul1r.
  move=> z; exact (@continuous_comp X X line _ _ z (@cd z) (cf _)).
have inside z (hz : mdist y z <= T*s+s) : weight f z = 1.
  by apply: on; rewrite aer_contact_shift_distance; exact: le_trans hz guard.
have room : 20*h <= s.
  apply: le_trans small; apply: ler_peMr (mulr_ge0 (ler0n R 20) (ltW hp)) _.
  by rewrite lerDl (le_trans ler01 t1).
apply: (@aer_separation_scalar_bound R n y s T h 20 Z j (place tau)
  (place P) (place Q) cz cj mt rt mp0 rp0 mq0 rq0 (weight f)
  C sp hp t1 (ltac:(by rewrite ler1n)) small cont (fun z => fr _) inside cn).
move=> z close.
exact (@aer_separation_scalar_placement R n x r a rp rho P Q mp mq y z T s h C U
  hp room guard near close (mass z close) estimate).
Qed.
End SeparationScalarAverage.
