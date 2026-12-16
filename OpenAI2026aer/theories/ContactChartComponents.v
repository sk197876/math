(** OpenAI (2026), proof of Proposition 4.3.
    Component estimates for the cube to which Lemma 4.2
    is applied. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ChartComponents.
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

(** Source for [aer_contact_chart_components]: blueprint eq:ct:nearhit-scalar
    and eq:ct:nearhit-cost. A continuous test on the compact
    cube may include the Gaussian and a second cut-off. *)
Theorem aer_contact_chart_components (w : Z -> line) :
    continuous w -> (forall z, 0 <= w z) ->
    [ /\ 0 <= term Q w, 0 <= term F w <= term P w,
      `|term N w - q * term H w| + term P w + term Q w <= V0 T w,
      term P w <= V0 T w & term N w - q * term H w <= V0 T w ].
Proof.
move=> cw wp.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have laws := @aer_contact_placed_laws R n x r a rp ap.
have [m1 [r1 _]] := laws N mn rn.
have [m2 [r2 _]] := laws H mh rh.
have [m3 [r3 _]] := laws rho mr rr.
have [m4 [r4 _]] := laws P mp pr.
have [m5 [r5 _]] := laws Q mq rq.
have [m6 [r6 _]] := laws F mf rf.
have order := @aer_contact_mass_variation_order R V N H rho q mn rn mh rh qp tv.
have pair := @aer_contact_placed_mass_order R n x r a N H rho q ap mn mh mr qp order.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
rewrite (@aer_contact_placed_total R n x r a rho P Q mr mp mq).
apply: (@aer_contact_components R Z (place N) (place H) (place rho)
  (place P) (place Q) (place F) q m1 r1 m2 r2 m3 r3 m4 r4 m5 r5 m6 r6
  qp pair _ w (aer_contact_test cz cw) wp)=> U.
have a0 : (0 <= a%:E)%E by rewrite lee_fin ltW.
exact (lee_wpmul2l a0 (far _)).
Qed.

Variables C c : R.
Local Notation A := (@aer_contact_combination R Z
  (place N) (place H) (place P) (place Q) (place F) q C c).

(** Source for [aer_contact_chart_action]: blueprint eq:ct:nearhit-bank.
    The estimate on the total variation gives the two bounds
    used in the comparison with the cut-off Gaussian. *)
Theorem aer_contact_chart_action :
    1 <= C -> 0 <= c <= 1 ->
    let M := V0 T (fun _ => 1) in
    [ /\ is_measure T, is_radon_measure T, M = fine ((a%:E * tau D)%E),
      @aer_contact_action R Z setT A ((1+(C+3))*M) &
      forall w : Z -> line, continuous w ->
        `|A w| <= (1+(C+3))*V0 T (fun z => `|w z|) ].
Proof.
move=> cp small M.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have order := @aer_contact_mass_variation_order R V N H rho q mn rn mh rh qp tv.
have [mt [rt [mass [da [v [av dom]]]]]] :=
  @aer_contact_chart_source R n x r a N H rho P Q F q C c
    rp ap mn rn mh rh mr rr mp pr mq rq mf rf qp order cp small far.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
have kp : 0 <= C+3 by lra.
have [act cmp] := @aer_localisation_signed R Z cz A T (C+3)
  mt rt v kp da av dom.
have one := @constant_integral R Z T mt (radon_compact_finite rt cz) 1.
rewrite mul1r in one.
split; first exact mt.
- exact rt.
- by rewrite /M (radon_valueP one) mass.
- exact act.
exact cmp.
Qed.
End ChartComponents.
