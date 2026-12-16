(** OpenAI (2026), Lemma 6.2. Physical radii and volume. *)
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

Section FluxPlacementBalls.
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
Local Notation val0 := (@aer_flux_placed R m y l).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Hypothesis lp : 0 < l.

(** Source for [aer_flux_placed_ball]: blueprint eq:pk:cube-range.
    The whole ball has a lift in the chart. *)
Lemma aer_flux_placed_ball (x : Y) (r : R) :
    G @` (cb x r) = cb (G x) (l* r).
Proof.
apply/seteqP; split.
- move=> _ [z hz <-].
  by rewrite /metric_closed_ball /= (@aer_flux_return_distance R m y l lp) (ler_pM2l lp).
move=> z hz; exists (F z); last exact (aer_flux_translateK y lp _).
rewrite /metric_closed_ball /=.
by rewrite -(ler_pM2l lp) -(@aer_flux_return_distance R m y l lp)
  (aer_flux_translateK y lp).
Qed.

(** Source for [aer_flux_placed_volume]: blueprint eq:st:scaling
    and eq:pk:bad-volume. This inequality applies to
    arbitrary subsets of the cube. *)
Lemma aer_flux_placed_volume (H : set Y) :
    (vol (G @` H) <= (l^+m)%:E * vol H)%E.
Proof.
have lip : @is_metric_lipschitz_bound R Y Y setT G l.
  split; first exact (ltW lp).
  by move=> z w _ _; rewrite (@aer_flux_return_distance R m y l lp).
have cmp := @hausdorff_lipschitz_on_bound R Y Y setT G l m H lip (subsetT _).
by rewrite (@euclidean_hausdorff_spherical_lebesgue R m _).1
  (@euclidean_hausdorff_spherical_lebesgue R m _).1 in cmp.
Qed.

(** Source for [aer_flux_placed_mass]: blueprint eq:pk:cube-range.
    The level estimate for a Gaussian average uses
    normalised masses. The configuration estimates
    use the physical masses on this same ball. *)
Lemma aer_flux_placed_mass (nu : measure) (x : Y) (r b : R) :
    mdist mid x <= 1 -> r <= 3 ->
    (val0 nu (cb x r) <= b%:E)%E ->
    (nu (cb (G x) (l* r)) <= (b* l^+m)%:E)%E.
Proof.
move=> near small.
have sub : cb x r `<=` cb mid (4*1).
  by move=> z; rewrite /metric_closed_ball /==> close;
    have := metric_triangle mid x z; lra.
rewrite (@aer_flux_placed_value R m y l lp nu (cb x r) sub) aer_flux_placed_ball.
have hp := exprn_gt0 m lp.
have nn : (0 <= (l^+m)%:E)%E by rewrite lee_fin (ltW hp).
move=> bound; have := lee_wpmul2l nn bound.
by rewrite muleA -!EFinM (mulfV (lt0r_neq0 hp)) mul1e [l^+m*b]mulrC.
Qed.
End FluxPlacementBalls.
