(** OpenAI (2026), Lemma 7.2. Return of a separated entry to the original cylinder. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureTube FailureNearest FailureProjector FailureBad.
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

Section FailureEntryScale.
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
Variables (S D K : set (X n)) (k : R).
Hypothesis tube : @aer_nearest_tube R n m S D k.
Local Notation S0 := (F @^-1` S).
Local Notation D0 := (F @^-1` D).
Local Notation K0 := (F @^-1` K).
Local Notation tube0 := (@aer_failure_tube R n m c a cp S D k tube).

(** Source for [aer_failure_entry_projection]: blueprint ce:failed.
    Use the original projection in the statement about entries. *)
Lemma aer_failure_entry_projection x :
    D0 x -> F (point S0 x) = point S (F x).
Proof.
move=> dx; exact (@aer_failure_projection R n c a cp S x (aer_tube_unique tube dx)).2.
Qed.

(** Source for [aer_failure_entry_scale]: blueprint ce:failed.
    Transfer membership of the exceptional set, both tilts and
    the bound on the displacement at the same point. *)
Lemma aer_failure_entry_scale (ell : R) (s : X m) (x : X n) :
    is_measure mu -> is_measure nu ->
    back K tube (c*:s) (c* ell) (F x) ->
    entry K0 tube0 s ell x.
Proof.
move=> mm mn [kx support ex base [T0 [dx [tan slope tilt gap]]]].
have dx0 : D0 x := dx.
have proj := aer_failure_entry_projection dx0.
split; first exact kx.
- exact ((@aer_failure_support R n m c a cp U V x).1 support).
- by rewrite -(@aer_failure_bad R m l p q a U V Q r c cp).
- rewrite -proj (@aer_failure_horizontal R m l p a c) in base.
  exact (scalerI (lt0r_neq0 cp) base).
exists T0, dx0.
have eqn := @aer_failure_projector R n m c a cp S _ _
  (aer_tube_manifold tube0) (aer_tube_manifold tube)
  (aer_tube_range tube0 dx0) (aer_tube_range tube dx) proj.
split.
- exact ((@aer_failure_plane R n m c a cp mu nu mm mn scale x T0).1 tan).
- by rewrite eqn.
- by rewrite eqn.
by move: gap; rewrite -proj allard_similarityB inner_normZ (gtr0_norm cp)
  [a0*(c* ell)]mulrCA -(mulrA c (a0*ell) (16:R)^-1) (ler_pM2l cp).
Qed.
End FailureEntryScale.
