(** OpenAI (2026), Lemma 5.1. Gaussian tests of the signed charge. *)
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

From OpenAI2026aer Require Import ContactGaussian ContactHeatKernel ContactMeasure
  ContactTransfer ContactNodeMass ContactChartComponents ContactFarRadon
  ExcessProtection ExcessSignedOrder ExcessPlace.
From Federer Require Import EuclideanLebesgueDimensions TopologicalBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessPlaced.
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
Variables N H rho P Q : measure.
Variable q : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation T := (place tau).

Local Notation V0 := (@radon_value R Z).
Local Notation term mu := (V0 (place mu)).
Hypotheses (rp : 0 < r) (ap : 0 < a).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Hypothesis qp : 0 < q.
Hypothesis tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho.

Variables C h b : R.
Local Notation j := (fun z : Z => (val z : X)).
Local Notation image mu := (measure_pushforward j (place mu)).
Local Notation vol := (@euclidean_lebesgue_measure R n).
Local Notation A := (@aer_contact_combination R Z
  (place N) (place H) (place P) (place Q) (place P) q C 0).
Local Notation G := (@aer_contact_gaussian R n l).
Local Notation avg := (@aer_contact_average R n G).

(** Source for [aer_excess_placed]: blueprint ex:bottom.
    At every positive scale on the closed cell the signed
    Gaussian average is bounded by the exceptional average
    and a small multiple of the average of the charge. *)
Theorem aer_excess_placed :
    0 < C -> 0 <= h -> 0 < b ->
    @aer_excess_split R n N H rho P Q q C h b ->
    exists E, [ /\ borel_set E,
      (forall U, U `<=` E -> ((a*b)%:E * vol U <= image tau U)%E) &
      forall y s, 0 < s ->
        A (fun z => G (y-j z,s)) <=
          h*avg (image tau) (y,s) +
          2*avg (measure_restrict (image tau) E) (y,s) ].
Proof.
move=> cp hn bp split0.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have order := @aer_contact_mass_variation_order R V N H rho q mn rn mh rh
  (ltW qp) tv.
have mt := @aer_contact_total_measure R V rho P Q mr mp mq.
have rt := @aer_contact_total_radon R V rho P Q mr rr mp pr mq rq.
have [B [bb cost dom]] := @aer_excess_signed_order R n N H rho P Q q C h b
  mn rn mh rh mr rr mp pr mq rq order qp cp hn split0.
have [me [re _]] := @aer_contact_far_restriction R n tau B mt rt bb.
have [be pay] :=
  @aer_excess_placed_volume R n x r a ap rp B tau b bp bb cost.
eexists; split; [exact be|exact pay|move=> y s sp].
have lp : 0 < l := mulr_gt0 (ltr0n R 16) rp.
have laws := @aer_contact_placed_laws R n x r a rp ap.
have [m1 [r1 _]] := laws N mn rn.
have [m2 [r2 _]] := laws H mh rh.
have [m3 [r3 _]] := laws P mp pr.
have [m4 [r4 _]] := laws Q mq rq.
have [m5 [r5 _]] := laws (measure_restrict tau B) me re.
have [m6 [r6 _]] := laws tau mt rt.
have up := @aer_excess_place_upper R n x r a N H P Q
  (measure_restrict tau B) q C h ap mh mp mq me qp cp hn dom.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V S.
pose f (z : X) := G (y-z,s).
have cf : continuous f.
  have cv := @aer_contact_gaussian_continuous R n l s lp sp.
  move=> z; exact (@continuous_comp X X line (fun u => y-u) (fun u => G (u,s)) z
    (@continuousB R X X (fun _ => y) id z (@cst_continuous X X y z)
      (@cvg_id X (nbhs z))) (cv _)).
have ft : continuous (fun z : Z => f (j z)).
  move=> z; exact (@continuous_comp Z X line j f z (@cj z) (cf _)).
have fp (z : Z) : 0 <= f (j z) :=
  ltW (@aer_contact_gaussian_positive R n l _ _ lp sp).
have le := @aer_excess_order_test R Z (place N) (place H)
  (place P) (place Q) (place (measure_restrict tau B)) q C h
  m1 r1 m2 r2 m3 r3 m4 r4 m5 r5 _ qp cp hn up (conj (aer_contact_test cz ft) fp).
have [_ _ _ pt _] := @aer_contact_chart_components R n x r a N H rho P Q P q
  rp ap mn rn mh rh mp pr mq rq mp pr (ltW qp) tv (fun _ => lexx _) _ ft fp.
rewrite -(@aer_excess_placed_restriction R n x r a rp B tau)
  (@aer_contact_node_average R n Z j _ cz cj m6 r6 l lp y s sp)
  (@aer_contact_node_average R n Z j _ cz cj m5 r5 l lp y s sp).
exact (le_trans le (lerD (ler_wpM2l hn pt) (lexx _))).
Qed.
End ExcessPlaced.
