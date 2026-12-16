(** OpenAI (2026), Lemma 7.2. The mass in the dilated cylinder. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureBounds.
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

Section FailureBoundsScale.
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

Local Notation sphere d := (@metric_closed_ball R (X d)).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q).
Local Notation box := (@aer_failure_bounds R m l p q O W Q).

(** Source for [aer_failure_closed_ball]: blueprint eq:ce:physicalparameters.
    Transport a closed ambient ball at the centre or at
    any of the smaller scales. *)
Lemma aer_failure_closed_ball (x : X n) t :
    sphere n (F x) (c* t) = F @` sphere n x t.
Proof.
rewrite (allard_similarity_image a cp); apply/seteqP; split=> y;
  rewrite /metric_closed_ball /=; have := @allard_similarity_distance R n c a cp x (g y);
  rewrite (allard_similarity_inverseK a cp)=> ->; by rewrite ler_pM2l.
Qed.

(** Source for [aer_failure_bounds_scale]: blueprint eq:ce:physicalparameters.
    The rescaled measure has the same upper density bound. *)
Lemma aer_failure_bounds_scale eps : start eps r -> box (c* r).
Proof.
move=> [sub margin mass _].
have ef z : F (g z) = z := allard_similarity_inverseK a cp z.
have reg z (hz : mapped z) : @aer_cylinder R m l a p q r (g z).
  by rewrite -(@aer_failure_cylinder R m l p q a c cp) /preimage /= ef.
split.
- by move=> z hz; exact (sub _ (reg _ hz)).
- move=> z sz hz.
  have sp : measure_support mu (g z).
    by apply/(@aer_failure_support R n m c a cp U V (g z)); rewrite ef.
  have small := (margin _ sp (reg _ hz)).1.
  rewrite -[z in q (z-0)](ef z) subr0 /allard_similarity linearZ /= inner_normZ
    (gtr0_norm cp) -(mulrA c r (2:R)^-1) (ler_pM2l cp).
  exact small.
move=> z t bz /andP[tp small].
have eqn : t = c*(t/c) by rewrite mulrC divfK ?gt_eqF.
have fa : F a = 0 by rewrite /allard_similarity subrr scaler0.
have bg : sphere n a r (g z).
  have e := @allard_similarity_distance R n c a cp a (g z).
  rewrite ef fa in e.
  by move: bz; rewrite /metric_closed_ball /= e (ler_pM2l cp).
have good : 0 < t/c <= r by rewrite divr_gt0 //= ler_pdivrMr // mulrC.
have high := mass _ _ bg good.
rewrite -[in leLHS](ef z) {1}eqn aer_failure_closed_ball scale.
have cn : (0 <= (c^+m)%:E)%E by rewrite lee_fin; exact (exprn_ge0 m (ltW cp)).
apply: le_trans (lee_wpmul2l cn high) _.
by rewrite -EFinM lee_fin mulrCA -exprMn -eqn.
Qed.
End FailureBoundsScale.
