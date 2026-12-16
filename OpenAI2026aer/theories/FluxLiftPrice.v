(** OpenAI (2026), Lemma 6.2. Recover the physical ball from the Gaussian estimate. *)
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
  SeparationDilation FluxPlacement FluxPlacementBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section FluxLiftPrice.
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

(** Source for [aer_flux_lift_volume]: blueprint eq:pk:moment-dilation.
    Divide the lower bound for the area by the chart volume. *)
Lemma aer_flux_lift_volume (c s v b : R) :
    0 < c -> 0 < s -> l* s <= v -> c* v^+m <= b ->
    c* s^+m <= price* b.
Proof.
move=> cp sp sub low.
have lp0 := mulr_gt0 lp sp.
rewrite -(ler_pM2l (exprn_gt0 m lp)) [in leRHS]mulrA mulfV ?gt_eqF ?exprn_gt0 //
  mul1r mulrCA -exprMn.
apply: le_trans low; apply: (ler_wpM2l (ltW cp)).
exact (lerXn2r m (ltW lp0) (ltW (lt_le_trans lp0 sub)) sub).
Qed.

(** Source for [aer_flux_lift_charge]: blueprint eq:pk:cube-range.
    The charge is given on the unit ball of radius w.
    We use the smaller physical ball of radius t and
    normalise it by the m-th power of the scale r. *)
Lemma aer_flux_lift_charge (nu : measure) (w t e s r : R) :
    is_measure nu -> w <= 3 -> t <= l* w ->
    0 <= e -> 0 < s -> l* s <= r ->
    (aer_flux_placed y l nu (cb x w) <= (e* s^+m)%:E)%E ->
    (nu (cb (G x) t) <= (e* r^+m)%:E)%E.
Proof.
move=> mn w3 tw en sp sr mass.
have sub : cb (G x) t `<=` cb (G x) (l* w).
  by move=> b hb; exact (le_trans hb tw).
have cmp := @aer_flux_placed_mass R m y l lp nu x w (e* s^+m) near w3 mass.
apply: (le_trans (measure_mono mn sub)).
apply: (le_trans cmp); rewrite lee_fin -mulrA [s^+m* l^+m]mulrC -exprMn.
have pos := mulr_gt0 lp sp.
exact (ler_wpM2l en (lerXn2r m (ltW pos) (ltW (lt_le_trans pos sr)) sr)).
Qed.

(** Source for [aer_flux_lift_ball]: blueprint eq:pk:cube-range.
    Use the strict inequality between the enlarged
    cube radius and the comparison radius. *)
Lemma aer_flux_lift_ball (t r : R) :
    l* t < r -> G @` (cb x t) `<=` ob (G x) r.
Proof.
move=> lt0; rewrite (@aer_flux_placed_ball R m y l lp).
by move=> z hz; exact (le_lt_trans hz lt0).
Qed.
End FluxLiftPrice.
