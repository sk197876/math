(** OpenAI (2026), Lemma 5.1. Exceptional projected tilt. *)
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

Section ExcessTiltException.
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
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variable K : set X.
Hypotheses (ck : compact K) (ku : K `<=` U).


Variables (p : X -> X) (M a : R) (B : set X) (e : L -> R).
Local Notation F := (fun z : L => p (pos z)).
Local Notation D := (measure_with_density V (real_total_integrand e)).
Local Notation tilt := (measure_pushforward F D).
Local Notation C := (2*M^+m).
Local Notation h := (C*a).
Hypotheses (stationary : variation U = 0%E)
  (lip : is_metric_lipschitz_bound K p M)
  (mp : 0 < M) (ap : 0 < a) (en : forall z, 0 <= e z)
  (covers : (U `&` measure_support mu) `&` (p @^-1` B) `<=` K)
  (bb : borel_set B) (fb : (H B < +oo)%E).
Local Notation high := [set y : X | B y /\ exists z : L,
  [ /\ K (pos z), measure_support mu (pos z), F z = y,
      partial_function_graph (tangent mu) (pos z) (inc z).2 & h < e z ]].

Local Lemma pay (A : set X) : A `<=` high -> (a%:E * H A <= tilt A)%E.
Proof.
move=> sub.
pose good := inc @` [set z : L | A (F z) /\ h < e z].
have lift y (ay : A y) :
    exists x T, [ /\ K x, measure_support mu x, p x = y,
      partial_function_graph (tangent mu) x T & good (x,T) ].
  have [_ [z [kz sz yz tz hz]]] := sub _ ay.
  exists (pos z),(inc z).2; split=> //.
  exists z; first by split=> //; rewrite yz.
  by rewrite /pos; case: (inc z).
have image := @aer_inward_entry_mass R n m U V mn ou integral K good ck ku
  X p M stationary lip A lift.
have hp : 0 < h := mulr_gt0 (mulr_gt0 (ltr0n R 2) (exprn_gt0 m mp)) ap.
have emb (z : L) (gz : (inc @^-1` good) z) : A (F z) /\ h < e z.
  by have [w hw eqn] := gz; have -> : z = w by apply: val_inj; exact: esym eqn.
have dens := real_finite_density_total_laws (measure_with_density_laws V (real_total_integrand e)).
have low := @nonnegative_density_set_lower_bound R L V D integral.1.1 (fun z => (e z)%:E)
  (inc @^-1` good) h dens (ltac:(by move=> z; rewrite lee_fin; exact: en))
  hp (ltac:(by move=> z gz; rewrite lee_fin; exact (ltW (emb _ gz).2))).
have md : is_measure D := @aer_weighted_image_measure R L L V integral.1.1 id e en.
have an : (0 <= a%:E)%E by rewrite lee_fin; exact: ltW ap.
apply: (le_trans (lee_wpmul2l an image)).
rewrite muleA -EFinM [a*C]mulrC.
exact (le_trans low (measure_mono md (fun z h0 => (emb z h0).1))).
Qed.

(** Source for [aer_excess_tilt_exception]: blueprint ex:bottom.
    Project all positions whose approximate tangent
    has tilt greater than h. Any set of projected points
    so obtained is paid for by the projected tilt. *)
Theorem aer_excess_tilt_exception :
    exists S, [ /\ borel_set S, S `<=` B,
      aer_excess_exceptional H tilt a S &
      measure_almost_everywhere V [set z : L | (B `\` S) (F z) -> e z <= h ] ].
Proof.
have md := @aer_weighted_image_measure R L X V integral.1.1 F e en.
have inc0 : high `<=` B by move=> y [by0 _].
have [S [bs inc1 sk bound]] := @aer_excess_hull R X H tilt a
  (@hausdorff_measure_is_measure R X m) (@hausdorff_measure_borel_regular R X m)
  md B high bb fb inc0 pay.
exists S; split=> //.
have ae := @aer_excess_preimage R n m U V mn ou integral K ck ku p B covers.
apply: (measure_almost_everywhere_mono integral.1.1 _ ae)=> z h0 [bz out].
have [kz sz tz] := h0 bz.
rewrite leNgt; apply/negP=> up; apply: out; apply: inc1.
by split=> //; exists z.
Qed.
End ExcessTiltException.
