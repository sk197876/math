(** OpenAI (2026), Lemma 6.2. Room for the rescaled patch. *)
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
  ContactTrace.

From Federer Require Import CoveringFamilyUP EuclideanHausdorffLebesgue
  EuclideanLebesgueDimensions HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ContactPlacement BaseDilation InwardSignedWeight
  SeparationDilation FluxPlacement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section FluxPatchRoom.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation V := [the metricType R of Y].
Local Notation cb := (@metric_closed_ball R V).
Local Notation ob := (@metric_open_ball R V).
Local Notation measure := (set Y -> \bar R).
Local Notation period := (16*1:R).
Local Notation mid := (@aer_contact_midpoint R m period).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation Z := [the metricType R of (@metric_subset R V cell)].
Local Notation inc := (fun z : Z => (val z : Y)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Variables (y : Y) (l : R).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation back := (@aer_base_dilation R T y l).
Local Notation price := ((l^+m)^-1).
Local Notation place := (@aer_contact_placed_measure R m 0 1 price).
Local Notation push := (fun nu : measure => measure_pushforward (unit : Y -> Y) nu).

Local Notation F := (@aer_flux_translate R m y l).
Local Notation G := (@aer_flux_return R m y l).
Variables (Q : set Y) (x : Y).
Local Notation centre := (x-shift).
Local Notation Q0 := ((unit : Y -> Y) @` Q).
Hypotheses (lp : 0 < l) (room : cb y (4* l) `<=` Q) (near : mdist mid x <= 1).

(** Source for [aer_flux_unit_centre]: blueprint eq:pk:cube-range. *)
Lemma aer_flux_unit_centre : mdist (0 : Y) centre <= 1.
Proof.
have eqn : (0 : Y)+shift = mid := @aer_contact_displacement_centre R m 0 1.
by rewrite -(aer_contact_shift_distance 0 centre shift) subrK eqn.
Qed.

(** Source for [aer_flux_unit_room]: blueprint pk:reverse.
    The patch needed for the frame and the estimates in
    the normal coordinates remains in the unit chart. *)
Lemma aer_flux_unit_room r :
    r <= 1 -> cb centre r `<=` Q0.
Proof.
move=> r1 z hz; exists (back z); last exact (aer_base_dilationK y lp _).
apply: room.
have close : mdist (0 : Y) z <= 4.
  apply: (le_trans (metric_triangle _ centre _)).
  have := lerD aer_flux_unit_centre (le_trans hz r1); by lra.
rewrite /metric_closed_ball /=.
have eqn : back 0 = y by rewrite /aer_base_dilation scaler0 add0r.
by rewrite -{1}eqn (aer_inward_scaled_distance y lp) [4* l]mulrC (ler_pM2l lp).
Qed.

(** Source for [aer_flux_patch_domain]: blueprint eq:pk:moment-dilation.
    The factor l in the physical radius is used only
    for the inverse change of coordinates. *)
Lemma aer_flux_patch_domain r :
    r <= l*1 -> cb (G x) r `<=` Q.
Proof.
move=> cap z hz.
have xy : mdist y (G x) <= l*1.
  rewrite -{1}(@aer_flux_centre R m y l).
  by rewrite (@aer_flux_return_distance R m y l lp) (ler_pM2l lp).
apply: room; apply: (le_trans (metric_triangle y (G x) z)).
have := lerD xy (le_trans hz cap); by move: lp; lra.
Qed.

(** Source for [aer_flux_cutoff_region]: blueprint eq:pk:moment-dilation.
    The cut-off is one throughout the physical patch on
    which the list entries are estimated. *)
Lemma aer_flux_cutoff_region r (f : Y -> R) :
    r <= l*1 -> (forall z, cb 0 2 z -> f z = 1) ->
    forall z, ob (G x) r z -> f (unit z) = 1.
Proof.
move=> cap one z hz; apply: one.
have low : mdist centre (unit z) <= 1.
  rewrite -(ler_pM2l lp) -(aer_inward_scaled_distance y lp)
    (aer_base_inverseK y lp).
  exact (le_trans (ltW hz) cap).
apply: (le_trans (metric_triangle _ centre _)).
by have := lerD aer_flux_unit_centre low; lra.
Qed.
End FluxPatchRoom.
