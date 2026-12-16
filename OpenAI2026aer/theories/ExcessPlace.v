(** OpenAI (2026), Lemma 5.1. The exceptional set on the periodic cell. *)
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

From Federer Require Import CoveringFamilyUP MeasureSupport.

From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ContactChartBalls ExcessSignedOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessPlace.
Variables (R : realType) (n : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Variables (N H P Q B : measure) (q C h : R).
Hypotheses (ap : 0 < a) (rp : 0 < r).

(** Source for [aer_excess_place_upper]: blueprint ex:bottom.
    The set estimate is homogeneous under translation
    and multiplication by the normalising factor. *)
Lemma aer_excess_place_upper :
    is_measure H -> is_measure P -> is_measure Q -> is_measure B ->
    0 < q -> 0 < C -> 0 <= h ->
    @aer_excess_upper R V N H P Q B q C h ->
    @aer_excess_upper R Z (place N) (place H) (place P)
      (place Q) (place B) q C h.
Proof.
move=> mh mp mq mb qp cp hn dom U.
pose L := D `&` ((fun y : X => (y+d)%R) @^-1` (j @` U)).
have an : (0 <= a%:E)%E by rewrite lee_fin (ltW ap).
have non (M : measure) (b : R) (mm : is_measure M) (bn : 0 <= b) :
    (0 <= b%:E*M L)%E.
  by apply: mule_ge0; [rewrite lee_fin|exact: measure_nonnegative].
have p1 := non H _ mh (mulr_ge0 (ler0n R 2) (ltW qp)).
have p2 := non P _ mp (addr_ge0 ler01 hn).
have p3 := non Q _ mq (ltW cp).
have p4 := non B _ mb (ler0n R 2).
have le := lee_wpmul2l an (dom L).
rewrite (ge0_muleDr _ (adde_ge0 (adde_ge0 p1 p2) p3) p4)
  (ge0_muleDr _ (adde_ge0 p1 p2) p3) (ge0_muleDr _ p1 p2) in le.
rewrite (muleCA a%:E _ (N L)) (muleCA a%:E _ (H L))
  (muleCA a%:E _ (P L)) (muleCA a%:E _ (Q L)) (muleCA a%:E _ (B L)) in le.
exact le.
Qed.

Variable E : set X.
Local Notation G := (fun z : X => z-d).
Local Notation bad := (G @^-1` (D `&` E)).
Local Notation shift := (fun y : X => (y+d)%R).
Local Notation vol := (@euclidean_lebesgue_measure R n).
Local Notation image mu := (measure_pushforward j (place mu)).
Variable tau : measure.

(** Source for [aer_excess_placed_restriction]: blueprint
    ex:bottom. The translated exceptional measure is
    the restriction of the translated charge. *)
Lemma aer_excess_placed_restriction :
    image (measure_restrict tau E) = measure_restrict (image tau) bad.
Proof.
rewrite !(@aer_contact_placed_image R n x r a rp).
apply: funext=> U; rewrite /measure_scale /measure_pushforward /measure_restrict.
congr (_ * tau _)%E; apply/seteqP; split.
- move=> y [ey [dy uy]]; split=> //.
  by split=> //; rewrite /preimage /G /= addrK.
by move=> y [dy [gy uy]]; rewrite /preimage /G /= addrK in gy; split; [exact gy.2|split].
Qed.

(** Source for [aer_excess_placed_volume]: blueprint ex:bottom.
    A subset of the translated exception costs at least
    a times the original threshold per unit volume. *)
Theorem aer_excess_placed_volume (b : R) :
    0 < b -> borel_set E ->
    (forall U, U `<=` E -> (b%:E * vol U <= tau U)%E) ->
    borel_set bad /\
    forall U, U `<=` bad -> ((a*b)%:E * vol U <= image tau U)%E.
Proof.
move=> bp be pay.
have cd := closed_borel_set (@metric_closed_ball_closed R V x (4*r)).
have gc : continuous (G : X -> X) := @aer_contact_shift_continuous R n (-d).
split; first exact (borel_function_preimage (continuous_borel_function gc)
  (borel_family_binary_intersection (borel_sets_family X) cd be)).
move=> U sub.
pose Y := D `&` (shift @^-1` U).
have ye : Y `<=` E.
  move=> y [dy uy]; have h0 := sub (shift y) uy.
  by rewrite /preimage /G /shift /= addrK in h0; exact h0.2.
have cover : U `<=` shift @` Y.
  move=> z uz; exists (z-d); last by rewrite /shift subrK.
  split; first exact (sub _ uz).1.
  by rewrite /preimage /shift /= subrK.
have lip : @is_metric_lipschitz_bound R X X setT shift 1.
  by split; [exact: ler01|move=> y z _ _; rewrite /shift aer_contact_shift_distance mul1r].
have le := le_trans (measure_mono (@hausdorff_measure_is_measure R X n) cover)
  (@hausdorff_lipschitz_on_bound R X X setT shift 1 n Y lip (subsetT _)).
rewrite expr1n mul1e (@euclidean_hausdorff_spherical_lebesgue R n U).1
  (@euclidean_hausdorff_spherical_lebesgue R n Y).1 in le.
have bn : (0 <= b%:E)%E by rewrite lee_fin (ltW bp).
have an : (0 <= a%:E)%E by rewrite lee_fin (ltW ap).
rewrite (@aer_contact_placed_image R n x r a rp tau) EFinM -muleA.
exact (lee_wpmul2l an (le_trans (lee_wpmul2l bn le) (pay Y ye))).
Qed.
End ExcessPlace.
