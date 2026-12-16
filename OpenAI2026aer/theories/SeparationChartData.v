(** OpenAI (2026), Proposition 4.3. The mass error and
    the three positive averages on the chart. *)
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
  GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation ContactActionAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationChartData.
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

(** Source for [aer_separation_chart_data]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. The
    combination on the representatives is evaluated in
    the original coordinates. The upper bound on the mass
    is used at the top scale. *)
Theorem aer_separation_chart_data (s : R) :
  [ /\ term N (w s)-q*term H (w s) = M s, term P (w s) = R0 P s,
    term Q (w s) = R0 Q s & term F (w s) = R0 F s ].
Proof.
have eqn mu mm rm := @aer_separation_translated_value R n x r a y f
  rp ap cf off mu s mm rm.
rewrite (eqn N mn rn) (eqn H mh rh) (eqn P mp pr) (eqn Q mq rq) (eqn F mf rf).
have ck := @euclidean_closed_metric_ball_compact R n x (4*r).
have pg := aer_local_gaussian_test (y-d) s ck cf off.
rewrite (aer_mass_action_value mn rn mh rh q pg (radon_value_integral mn rn pg)
  (radon_value_integral mh rh pg)).
by split=> //; ring.
Qed.

(** Source for [aer_separation_chart_bounds]: blueprint
    eq:ct:contact-envelope and eq:ct:nearhit-scalar. The far
    tilt is part of the tilt at each positive scale. *)
Theorem aer_separation_chart_bounds (s : R) :
  0 < s ->
  [ /\ 0 <= R0 Q s, 0 <= R0 F s <= R0 P s,
     R0 P s <= V0 T (w s) & M s <= V0 T (w s) ].
Proof.
move=> sp.
have ck := @euclidean_closed_metric_ball_compact R n x (4*r).
have pg := aer_local_gaussian_test (y-d) s ck cf off.
have cw : continuous (w s : Z -> line).
  rewrite (@aer_separation_translate_test R n x r y f s).
  move=> z; exact (@continuous_comp Z X line _ _ z
    (@aer_separation_unshift R n x r z) (pg.1 _)).
have wp z : 0 <= (w s) z.
  exact (mulr_ge0 (andP (fr _)).1 (ltW (aer_gaussian_positive y n sp _))).
have [me pe qe fe] := aer_separation_chart_data s.
rewrite -me -pe -qe -fe.
have components := @aer_contact_chart_components R n x r a
  N H rho P Q F q rp ap mn rn mh rh mp pr mq rq mf rf qp tv far.
have [first second _ third fourth] := components (w s) cw wp.
by split.
Qed.
End SeparationChartData.
