(** OpenAI (2026), Lemma 7.2. Return of the two entries to the original cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From Federer Require Import MetricDensities MeasureApproximateTangentUP PartialFunctionUP
  LipschitzUP TangentConeUP.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TiltBlock NearestTube ShapeTrace InwardFailedEntries
  FailureSimilarity FailurePlane FailureDensity FailureCylinder.
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureTube FailureNearest FailureProjector FailureBad FailurePairs FailureChargeScale
  FailureEntryScale FailureCarrierScale.
From Allard Require Import AllardLocalVarifoldSimilarity AllardLocalIntegralDensity.
From Federer Require Import MeasureScaleIntegral MeasurePushforward SummableRealArithmetic.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePairsScale.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation point S := (@federer1959_nearest_point R n (@closure (X n) S)).
Variables (Q j : nat) (r a0 b0 h M : R).
Local Notation bad := (@aer_cylinder R m l a p q r `\` @aer_density_stratum R n m U V Q).
Local Notation entry := (@aer_inward_failed_entry R n m U V T horizontal bad a0).
Variable c : R.
Hypothesis cp : 0 < c.
Local Notation F := (@allard_similarity R n c a).
Local Notation g := (@allard_similarity_inverse R n c a).
Local Notation O := ((g : X n -> X n) @^-1` U).
Local Notation img := (@aer_failure_image R n c a cp U).
Local Notation W := (@allard_local_similarity R n m c a U O img V).
Local Notation nu := (@local_varifold_weight R n m O W).
Local Notation scale := (@aer_failure_weight R n m c a cp U V).
Local Notation top := (fun z : X n => (p (z-0) : X m)).
Local Notation mapped := (@aer_cylinder R m l 0 p q (c* r)).
Local Notation wrong := (mapped `\` @aer_density_stratum R n m O W Q).
Local Notation back := (@aer_inward_failed_entry R n m O W T top wrong a0).

Local Notation F0 := (@allard_similarity R m c 0).
Local Notation pairs := (@aer_failure_pairs R m l T p q 0 O W Q j (c* r) a0 b0 h M).
Local Notation patch := (@aer_inward_failed_patch R n m U V T horizontal bad j
  a0 (b0* c^+j/c) h M).

(** Source for [aer_failure_pairs_scale]: blueprint eq:ce:charge.
    Return both entries over each point of the projected set.
    The charge is independent of the ambient scale. Only the
    coefficient of the lower bound for the separation changes. *)
Theorem aer_failure_pairs_scale (w : X m) (ell : R) :
    is_measure mu -> is_measure nu ->
    pairs (c*:w) (c* ell) -> patch w ell.
Proof.
move=> mm mn [S [D [K [k [tube [A [ck kd lip size0 heavy]]]]]]].
pose S0 := (F @^-1` S).
pose D0 := (F @^-1` D).
pose K0 := (F @^-1` K).
pose tube0 := @aer_failure_tube R n m c a cp S D k tube.
have [cc ku bound] := @aer_failure_carrier_scale R m l p a U M c cp S D K k
  tube ck kd lip.
exists S0,D0,K0,(c* k),tube0,(F0 @^-1` A); split.
- exact cc.
- exact ku.
- exact bound.
- exact (@aer_failure_charge_scale R m h M c cp A ell size0).
move=> s hs.
have [close [x [y [ex ey eqn gap]]]] := heavy (F0 s) hs.
split; first exact (@aer_failure_radius_scale R m a0 c cp ell s w close).
have ef z : F (g z) = z := allard_similarity_inverseK a cp z.
have ep : F0 s = c*:s by rewrite /allard_similarity subr0.
have one z (hit : back K tube (F0 s) (c* ell) z) :
    entry K0 tube0 s ell (g z).
  apply: (@aer_failure_entry_scale R m l T p q a U V Q r a0 c cp S D K k
    tube ell s (g z) mm mn).
  by rewrite ef -ep.
have proj z (hit : back K tube (F0 s) (c* ell) z) :
    F (point S0 (g z)) = point S z.
  have [kz _ _ _ _] := hit.
  have dx : D0 (g z) by rewrite /D0 /preimage /= ef; exact (kd _ kz).2.
  by rewrite (@aer_failure_entry_projection R m l a c cp S D k tube _ dx) ef.
exists (g x),(g y); split.
- exact (one _ ex).
- exact (one _ ey).
- by apply: (can_inj (allard_similarityK a cp)); rewrite (proj _ ex) (proj _ ey).
by apply: (@aer_failure_gap R m l a j b0 c cp); rewrite !ef.
Qed.
End FailurePairsScale.
