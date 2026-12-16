(** OpenAI (2026), Lemma 7.2. The charge per failed ball. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals.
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

Section FailureChargeScale.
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
Local Notation g0 := (@allard_similarity_inverse R m c 0).

(** Source for [aer_failure_charge_scale]: blueprint eq:ce:charge.
    The factor in the lower bound is independent of the
    scale of the whole cylinder. *)
Lemma aer_failure_charge_scale (A : set (X m)) ell :
    ((2* M^+m*(h*(c* ell)^+m))%:E <= HT A)%E ->
    ((2* M^+m*(h* ell^+m))%:E <= HT (F0 @^-1` A))%E.
Proof.
have ip : 0 < c^-1 by rewrite invr_gt0.
have nn : (0 <= ((c^-1)^+m)%:E)%E by rewrite lee_fin; exact (exprn_ge0 m (ltW ip)).
have eqn : @allard_similarity R m c^-1 (-(c*:0)) = g0.
  by apply: funext=> y; exact (@allard_similarity_inverseE R m c 0 cp y).
rewrite -(allard_similarity_inverse_image 0 cp) -eqn
  (@allard_similarity_hausdorff R m m c^-1 _ ip).
move=> high; apply: le_trans _ (lee_wpmul2l nn high).
rewrite -EFinM lee_fin exprMn.
have eq : (c^-1)^+m* c^+m = 1 by rewrite -exprMn mulVf ?(gt_eqF cp) // expr1n.
by rewrite [in leRHS]mulrCA [(c^-1)^+m*(h*_)]mulrCA
  [(c^-1)^+m*(_*_)]mulrA eq mul1r.
Qed.

(** Source for [aer_failure_gap]: blueprint ce:failed.
    Divide the rescaled height by the ambient similarity
    factor after raising the radius to the prescribed power. *)
Lemma aer_failure_gap ell x y :
    12* b0*(c* ell)^+j <= N n (F x-F y) ->
    12*(b0* c^+j/c)* ell^+j <= N n (x-y).
Proof.
rewrite allard_similarityB inner_normZ (gtr0_norm cp) exprMn => le.
have eqn : c*(12*(b0* c^+j/c)* ell^+j) = 12* b0*(c^+j* ell^+j).
  by field; rewrite (gt_eqF cp).
by rewrite -(ler_pM2l cp) eqn.
Qed.

(** Source for [aer_failure_radius_scale]: blueprint ce:failed,
    the small ball in the horizontal plane. *)
Lemma aer_failure_radius_scale ell (s w : X m) :
    N m (F0 s-c*:w) <= a0*(c* ell)/16 ->
    N m (s-w) <= a0* ell/16.
Proof.
by rewrite /allard_similarity subr0 -scalerBr inner_normZ (gtr0_norm cp)
  [a0*(c* ell)]mulrCA -(mulrA c (a0*ell) (16:R)^-1) (ler_pM2l cp).
Qed.
End FailureChargeScale.
