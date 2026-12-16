(** OpenAI (2026), Lemma 7.2. Fibres with a large tilt. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight ProjectionMass.
From Federer Require Import EuclideanDistributionMeasureContext MetricDensityZeroPowerMass.
From mathcomp Require Import lra ring.
From Federer Require Import MeasureDensity MeasureDensityUP MeasureDensityBounds
  SummableRealFunctionUP NonnegativeDensitySetLowerBound RealFiniteDensityIntegral
  TopologicalBorel BorelRegularMeasureUP.
From OpenAI2026aer Require Import ExcessCarrier ExcessHull
  InwardEntryMass WeightedImage.
From Federer Require Import MeasureSplit.
From Federer Require Import HausdorffClosedCoverAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitHigh.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Variables (p : X -> X) (e : L -> R) (B : set X).
Local Notation F := (fun z : L => p (pos z)).
Local Notation D := (measure_with_density V (real_total_integrand e)).
Local Notation tilt := (measure_pushforward F D).

(** Source for [aer_failure_split_high]: blueprint ce:failed.
    We use all the positions with an approximate tangent
    whose tilt exceeds the threshold, including any
    exceptional fibres of the area formula. *)
Definition aer_failure_split_high : set X :=
  [set y | B y /\ exists z : L,
    [ /\ measure_support mu (pos z), F z = y,
      partial_function_graph (tangent mu) (pos z) (inc z).2 & 1/32 < e z ]].

(** Source for [aer_failure_split_high_price]: blueprint ce:failed.
    Project the set of high tilts by the Lipschitz map
    on a compact subset of the tube. No measurable
    ordering of the entries is required. *)
Theorem aer_failure_split_high_price K :
    (m <= n)%N -> open U -> is_local_integral_varifold V ->
    variation U = 0%E -> compact K -> K `<=` U ->
    is_metric_lipschitz_bound K p 64 ->
    (forall z, 0 <= e z) ->
    (U `&` measure_support mu) `&` (p @^-1` B) `<=` K ->
    (H aer_failure_split_high <= (2*64^+m*32)%:E * tilt B)%E.
Proof.
move=> mn ou integral stationary ck ku lip en covers.
pose good := inc @` [set z : L | B (F z) /\ 1/32 < e z].
have lift y (ay : aer_failure_split_high y) :
    exists x T, [ /\ K x, measure_support mu x, p x = y,
      partial_function_graph (tangent mu) x T & good (x,T) ].
  have [by0 [z [sz yz tz hz]]] := ay.
  have bz : B (F z) by rewrite yz.
  have kz := covers _ (conj (conj (set_valP z) sz) bz).
  exists (pos z),(inc z).2; split=> //.
  exists z; first by split.
  by rewrite /pos; case: (inc z).
have image := @aer_inward_entry_mass R n m U V mn ou integral K good ck ku
  X p 64 stationary lip aer_failure_split_high lift.
have hp : (0:R) < 1/32 by rewrite divr_gt0 ?ltr0n.
have emb (z : L) (gz : (inc @^-1` good) z) : B (F z) /\ 1/32 < e z.
  by have [w hw eqn] := gz; have -> : z = w by apply: val_inj; exact: esym eqn.
have dens := real_finite_density_total_laws (measure_with_density_laws V (real_total_integrand e)).
have low := @nonnegative_density_set_lower_bound R L V D integral.1.1 (fun z => (e z)%:E)
  (inc @^-1` good) (1/32) dens (ltac:(by move=> z; rewrite lee_fin; exact: en))
  hp (ltac:(by move=> z gz; rewrite lee_fin; exact (ltW (emb _ gz).2))).
have md : is_measure D := @aer_weighted_image_measure R L L V integral.1.1 id e en.
have nn : (0 <= (2*64^+m*32:R)%:E)%E by rewrite lee_fin !mulr_ge0 ?exprn_ge0 ?ler0n.
have step := lee_wpmul2l nn (le_trans low (measure_mono md (fun z h0 => (emb z h0).1))).
have eqn : (2:R)*64^+m*32*(1/32) = 2*64^+m by field.
by rewrite muleA -EFinM eqn in step; exact (le_trans image step).
Qed.
End FailureSplitHigh.
