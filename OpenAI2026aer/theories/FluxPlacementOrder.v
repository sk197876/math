(** OpenAI (2026), Lemma 6.2. The mass of a subset of the cube. *)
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

Section FluxPlacementOrder.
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

(** Source for [aer_flux_placed_subset]: blueprint
    eq:pk:cube-range. Every subset of the fourfold
    enlargement returns to the physical chart. *)
Lemma aer_flux_placed_subset (H : set Y) :
    H `<=` cb mid (4*1) -> G @` H `<=` cb y (4* l).
Proof.
move=> sub.
have big : G @` H `<=` G @` cb mid (4*1).
  by move=> _ [z hz <-]; exists z=> //; exact (sub _ hz).
by rewrite (@aer_flux_placed_ball R m y l lp) (@aer_flux_centre R m y l)
  mulr1 mulrC in big.
Qed.

(** Source for [aer_flux_placed_order]: blueprint
    eq:pk:bad-mass. The same normalisation applies to
    both measures. The change in volume cancels the
    normalisation in the area bound. *)
Theorem aer_flux_placed_order (nu tau : measure) (L : R) :
    is_measure tau -> 0 <= L ->
    (forall D, D `<=` cb y (4* l) -> (nu D <= L%:E * vol D + tau D)%E) ->
    forall H, H `<=` cb mid (4*1) ->
      (val0 nu H <= L%:E * vol H + val0 tau H)%E.
Proof.
move=> mt ln order H sub.
have hp := exprn_gt0 m lp.
have nn : (0 <= price%:E)%E by rewrite lee_fin invr_ge0 (ltW hp).
have en : (0 <= L%:E)%E by rewrite lee_fin.
have cap := order _ (aer_flux_placed_subset sub).
have size := @aer_flux_placed_volume R m y l lp H.
have nv := measure_nonnegative (euclidean_lebesgue_is_measure R m) (G @` H).
rewrite !(@aer_flux_placed_value R m y l lp _ H sub).
apply: le_trans (lee_wpmul2l nn cap) _.
rewrite (ge0_muleDr _ (mule_ge0 en nv) (measure_nonnegative mt _)).
apply: leeD=> //.
apply: le_trans (lee_wpmul2l nn (lee_wpmul2l en size)) _.
by rewrite muleCA (muleA price%:E) -EFinM mulVf ?gt_eqF // mul1e.
Qed.
End FluxPlacementOrder.
