(** OpenAI (2026), Lemma 7.2. The separation estimate in the original coordinates. *)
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
  LipschitzUP TangentConeUP EuclideanBallVolume MetricClosedBalls.
From Allard Require Import AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TiltBlock NearestTube ShapeTrace InwardFailedEntries
  FailureSimilarity FailurePlane FailureDensity FailureCylinder.
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureNormalized FailureBoundsScale FailurePairsScale
  FitPatchData FailurePatchScale.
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

Section FailureReturn.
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
Variable frame : mk2_8_2_projections T p q.
Local Notation vertical := (fun z : X n => q (z-a)).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation delta f z := (vertical z-f (horizontal z)).
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame).
Local Notation normed := (@aer_failure_normalized R m l T p q Q frame).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation patch := (@aer_inward_failed_patch R n m U V T horizontal bad j).

(** Source for [aer_failure_return]: blueprint eq:ce:physicalparameters,
    eq:ce:charge. Apply the estimate on the smaller physical
    cylinder and transfer the pairs to the original coordinates. *)
Theorem aer_failure_return (J k : nat) (C0 D u s ell : R) y f :
    open U -> is_local_integral_varifold V -> stationary ->
    normed J j k C0 u a0 b0 h D ->
    r = 512* s -> 0 < c* s <= u -> M = (c* s)^+J -> start M r ->
    0 < ell <= s -> N m y <= s ->
    data r s ell M C0 j J k y f ->
    (exists z, [ /\ measure_support mu z, cyl z,
      B y (64* ell) (horizontal z) & M*(ell/s)^+j.-1* ell < N l (delta f z) ]) ->
    forall w, N m (y-w) < 30* ell ->
      patch a0 (b0* c^+j/c) h D w ell.
Proof.
move=> ou iv stat transfer rs small norm st /andP[ep es] ys fit
  [z [sz cz near off]] w wy.
have [iw vs] := @aer_failure_stationary R n m c a cp U V ou iv stat.
have oo := @aer_failure_open R n c a cp U ou.
have mm := local_varifold_weight_is_measure iv.1.
have mn := local_varifold_weight_is_measure iw.1.
have bound := @aer_failure_bounds_scale R m l p q a U V Q r c cp M st.
have supp := @aer_failure_support R n m c a cp U V.
have cut (A : set (X n)) : nu A = ((c^+m)%:E* mu (F @^-1` A))%E by [].
have fit0 := @aer_failure_patch_scale R m l T p q a U V c y ell f cp
  O W Q r mm cut frame supp s M C0 j J k fit.
have pt := @aer_failure_point_scale R m l p q a U V c y ell f cp
  O W r supp z _ sz cz near off.
have rs0 : c* r = 512*(c* s) by rewrite rs mulrCA.
have es0 : 0 < c* ell <= c* s by rewrite mulr_gt0 //= (ler_pM2l cp).
have ys0 : N m (c*:y) <= c* s by rewrite inner_normZ (gtr0_norm cp) (ler_pM2l cp).
have frac : c* ell/(c* s) = ell/s by rewrite invfM mulrACA mulfV ?(gt_eqF cp) // mul1r.
apply: (@aer_failure_pairs_scale R m l T p q a U V Q j r a0 b0 h D c cp w ell mm mn).
apply: (transfer O W oo iw vs _ _ _ rs0 small norm bound _ _ _ es0 ys0 fit0).
- by exists (F z); rewrite frac.
by rewrite -scalerBr inner_normZ (gtr0_norm cp) [30*(c* ell)]mulrCA (ltr_pM2l cp).
Qed.
End FailureReturn.
