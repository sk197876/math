(** OpenAI (2026), Lemma 7.2. Tests in the dilated cylinder. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FailureCylinder.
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

Section FailureTests.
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
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation fn := (E m -> E l).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation scalar := (@aer_glued_jet R (E m) R^o (N m) abs (GN m) ga).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variables (c : R) (y : E m) (ell : R) (f : fn).
Hypothesis cp : 0 < c.
Local Notation F := (@allard_similarity R n c a).
Local Notation F0 := (@allard_similarity R m c 0).
Local Notation W0 := (@allard_similarity_inverse R n c a).
Local Notation mapped r := (@aer_cylinder R m l 0 p q (c* r)).
Local Notation Y := (c *: y).
Local Notation ell0 := (c* ell).
Local Notation g := (fun z => c *: f (c^-1 *: z)).
Local Notation top := (fun z : X n => p (z-0)).
Local Notation bottom := (fun z : X n => q (z-0)).
Local Notation base z := (ell0^-1 *: (top z-Y)).
Local Notation disp z := (bottom z-g (top z)).
Variables (nu : set (X n) -> \bar R) (r : R).
Hypotheses (mm : is_measure mu) (scale : forall A, nu A = ((c^+m)%:E* mu (F @^-1` A))%E).
Local Notation scaled := (measure_restrict nu (mapped r)).

(** Source for [aer_failure_test_integral]: blueprint
    eq:ce:physicalparameters. Restrict on the original
    cylinder before taking the image. *)
Lemma aer_failure_test_integral (u : E n -> R) I :
  int (cut r) (fun z => u (F z)) I -> int scaled u (c^+m* I).
Proof.
move=> test.
have same : scaled = measure_scale (c^+m) (measure_pushforward F (cut r)).
  apply: funext=> A.
  by rewrite /measure_restrict scale /measure_scale /measure_pushforward /measure_restrict
    preimage_setI (@aer_failure_cylinder R m l p q a c cp r).
have mc := measure_restrict_is_measure mm (cylinder r).
rewrite same EFinM.
exact (@measure_scale_integral R (X n) _ (measure_pushforward_is_measure F mc)
  _ (exprn_gt0 m cp) _ _ (@aer_real_pushforward R (X n) _ mc (X n) F u I test)).
Qed.

(** Source for [aer_failure_test_mass]: blueprint
    eq:ce:fitenergy. Normalisation of a scalar mass test. *)
Lemma aer_failure_test_mass (u : E m -> R) I :
    int (cut r) (fun z => u (coord y ell z)) I ->
    int scaled (fun z => u (base z)) (c^+m* I).
Proof.
move=> test; apply: aer_failure_test_integral.
have same : (fun z => u (base (F z))) = (fun z => u (coord y ell z)).
  by apply: funext=> z; rewrite (@aer_failure_coordinates R m l p a c y ell cp).
by rewrite same.
Qed.

(** Source for [aer_failure_test_moment]: blueprint
    eq:ce:moment. The displacement supplies the extra
    power of c in the first moment. *)
Lemma aer_failure_test_moment (u : E m -> R) (i : 'I_l) I :
    int (cut r) (fun z => delta f z i* u (coord y ell z)) I ->
    int scaled (fun z => disp z i* u (base z)) (c^+m*(c* I)).
Proof.
move=> test; apply: aer_failure_test_integral.
have same : (fun z => disp (F z) i* u (base (F z))) =
    (fun z => c*(delta f z i* u (coord y ell z))).
  apply: funext=> z.
  rewrite (@aer_failure_coordinates R m l p a c y ell cp)
    (@aer_failure_displacement R m l p q a c f cp).
  by rewrite ffunE /= mulrA.
rewrite same.
exact (real_total_integral_scale (measure_restrict_is_measure mm (cylinder r)) c test).
Qed.
End FailureTests.
