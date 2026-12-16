(** OpenAI (2026), Proposition 7.4. Pairs of entries over a subset of positive base measure *)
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
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight.
From mathcomp Require Import lra ring.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import NearestTube TubeTilt ShapeTrace TiltBlock FailedBalls
  FailureCharge FailureTent.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardFailedEntries.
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

Local Notation hA := (@euclidean_inner_productP R m).
Local Notation T := (R_n R m).
Local Notation Y := (inner_metric_space hA).
Local Notation NT := (inner_norm hA).
Local Notation HT := (@hausdorff_measure R Y m).
Local Notation p S := (@federer1959_nearest_point R n (closure S)).
Variables (H0 : G) (horizontal : X -> Y) (bad : set X) (j : nat) (a0 b0 c M : R).


(** Source for [aer_inward_failed_entry]: blueprint ce:failed.
    We record the multiplicity defect, together with the tilt
    of the entry and the slope of the failed fit. The small
    displacement bound is needed only for changing projections. *)
Definition aer_inward_failed_entry (F D K : set X) (k : R)
    (tube : @aer_nearest_tube R n m F D k) (s : Y) (ell : R) (x : X) :=
  [ /\ K x, measure_support mu x, bad x, horizontal (p F x) = s &
    exists (T0 : G) (dx : D x),
      let A := aer_tangent_plane (aer_tube_manifold tube) (aer_tube_range tube dx) in
      [ /\ partial_function_graph (tangent mu) x T0,
        aer_tilt H0 A <= 1/32, aer_tilt A T0 <= 1/32 &
        N (x-p F x) <= a0*ell/16 ] ].

(** Source for [aer_inward_failed_patch]: blueprint ce:failed
    and ce:center, eq:ce:charge. Measure the projected set in
    horizontal coordinates. The constant in its lower bound
    includes the Lipschitz factor in Federer (1969), 2.10.11. *)
Definition aer_inward_failed_patch (w : Y) (ell : R) :=
  exists (F D K : set X) (k : R) (tube : @aer_nearest_tube R n m F D k) (B : set Y),
    [ /\ compact K, K `<=` U,
      @is_metric_lipschitz_bound R X Y K (fun x => horizontal (p F x)) M,
      ((2*M^+m*(c*ell^+m))%:E <= HT B)%E &
      forall s, B s -> NT (s-w) <= a0*ell/16 /\
      exists x y, [ /\ aer_inward_failed_entry K tube s ell x,
        aer_inward_failed_entry K tube s ell y,
        p F x = p F y & 12*b0*ell^+j <= N (x-y) ] ].

(** Source for [aer_inward_failed_pairs]: blueprint ce:failed.
    The same constants work for all first failures and all
    centres in the smaller ball. *)
Definition aer_inward_failed_pairs (failures : set (Y * R)) :=
  forall y ell, failures (y,ell) ->
    0 < ell /\ forall w, NT (y-w) < 30*ell -> aer_inward_failed_patch w ell.

(** Source for [aer_inward_cancel_lipschitz]: blueprint ce:center,
    eq:ce:charge, and ce:weights, before eq:ce:payingweights.
    Cancel the Lipschitz factor without assuming finiteness of
    the measure of the entries. *)
Lemma aer_inward_cancel_lipschitz (ell : R) (u : \bar R) :
  0 < M ->
  ((2*M^+m*(c*ell^+m))%:E <= (2*M^+m)%:E*u)%E ->
  ((c*ell^+m)%:E <= u)%E.
Proof.
move=> mp bound.
have pos : 0 < 2*M^+m by rewrite mulr_gt0 // exprn_gt0.
have nn : (0 <= ((2*M^+m)^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have le := lee_wpmul2l nn bound.
have cancel (a : R) (ap : 0 < a) (v : \bar R) :
    (a^-1%:E * (a%:E*v) = v)%E.
  by rewrite muleA -EFinM (mulVf (lt0r_neq0 ap)) mul1e.
rewrite EFinM (cancel _ pos) (cancel _ pos) in le.
exact le.
Qed.

Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E) (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (mp : 0 < M) (small : 0 < a0 <= 1).

(** Source for [aer_inward_failure_charge]: blueprint ce:center,
    eq:ce:charge. Every defect used for a failed ball projects
    inside that ball in the original horizontal coordinates. *)
Theorem aer_inward_failure_charge (failures : set (Y * R)) (r : R) :
  (forall y ell, failures (y,ell) -> NT y+ell <= r) ->
  aer_inward_failed_pairs failures -> aer_failure_charge failures
    (measure_pushforward horizontal (measure_restrict mu bad)) c r.
Proof.
move=> bound pairs w ell fail.
have [ep pick] := pairs _ _ fail.
have hit : NT (w-w) < 30*ell by rewrite subrr inner_norm0 mulr_gt0.
have [F [D [K [k [tube [B [ck ku near mass entries]]]]]]] := pick _ hit.
split=> //; first exact (bound _ _ fail).
pose A := [set x : X | K x /\ measure_support mu x /\
  bad x /\ NT (horizontal x-w) < ell].
have ak : A `<=` K by move=> x [kx _].
have support : A `<=` measure_support mu by move=> x [_ [sx _]].
have cover : B `<=` (fun x => horizontal (p F x)) @` A.
  move=> s bs; have [close [x [y [[kx sx bx eq [Q [dx [_ _ _ disp]]]] _ _ _]]]] :=
    entries s bs.
  exists x=> //; split=> //; split=> //; split=> //.
  have tri := inner_norm_triangle hA (horizontal x-horizontal (p F x)) (horizontal (p F x)-w).
  rewrite addrA subrK in tri.
  have le := le_trans (lip x (p F x)) disp.
  rewrite -eq in close.
  have step := ler_piMl (ltW ep) (andP small).2.
  by lra.
have low := le_trans (measure_mono (@hausdorff_measure_is_measure R Y m) cover)
  (@hausdorff_lipschitz_on_bound R X Y K (fun x => horizontal (p F x)) M m A near ak).
have lower := aer_compact_support_weight ou integral stationary ck ku ak support.
have sub : A `<=` bad `&` (horizontal @^-1` @metric_open_ball R Y w ell).
  move=> x [_ [_ [bx le]]]; split=> //.
  change (NT (w-horizontal x) < ell); by rewrite -inner_normN opprB.
have up := le_trans lower (measure_mono (local_varifold_weight_is_measure integral.1) sub).
apply: (aer_inward_cancel_lipschitz mp); apply: (le_trans mass); apply: (le_trans low).
have nn : (0 <= (2*M^+m)%:E)%E.
  rewrite lee_fin; exact (mulr_ge0 (ler0n R 2) (exprn_ge0 m (ltW mp))).
apply: (le_trans _ (lee_wpmul2l nn up)).
have half : 2*M^+m*(1/2) = M^+m by rewrite mul1r [2*_]mulrC mulfK ?pnatr_eq0.
by rewrite muleA -EFinM half.
Qed.
End InwardFailedEntries.
