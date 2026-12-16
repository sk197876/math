(** OpenAI (2026), Lemma 7.2. Mass and centre estimates in the new units. *)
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
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FitPatchData FailureCylinder FailureTests.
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

Section FailureTestBounds.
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
Variables (O : set (X n)) (W : set (@metric_subset R GB (pi @^-1` O)) -> \bar R).
Local Notation nu := (@local_varifold_weight R n m O W).
Variables (Q : nat) (r : R).
Hypotheses (mm : is_measure mu) (scale : forall A, nu A = ((c^+m)%:E* mu (F @^-1` A))%E).
Local Notation scaled := (measure_restrict nu (mapped r)).

(** Source for [aer_failure_mass_estimate]: blueprint
    eq:ce:fitenergy. The integer in the projected mass
    estimate is the same at both scales. *)
Theorem aer_failure_mass_estimate D :
  @aer_fit_patch_mass R m l p q a U V Q r ell y D ->
  @aer_fit_patch_mass R m l p q 0 O W Q (c* r) ell0 Y D.
Proof.
move=> cost u test.
have [I [J [it jt high]]] := cost u test.
exists (c^+m * I),J; split=> //.
- exact (@aer_failure_test_mass R m l p q a U V c y ell cp nu r mm scale u I it).
rewrite exprMn -mulrA -mulrBr normrM (gtr0_norm (exprn_gt0 m cp)) [D*_]mulrCA.
exact (ler_wpM2l (ltW (exprn_gt0 m cp)) high).
Qed.

(** Source for [aer_failure_centre_estimate]: blueprint
    eq:ce:moment. The normalised first moment and the
    class of tests do not depend on the physical scale. *)
Theorem aer_failure_centre_estimate k D :
  @aer_fit_patch_centre R m l p q a U V r ell y f k D ->
  @aer_fit_patch_centre R m l p q 0 O W (c* r) ell0 Y g k D.
Proof.
move=> cost i u test.
have [I [it high]] := cost i u test.
exists (c^+m*(c* I)); split.
- exact (@aer_failure_test_moment R m l p q a U V c y ell f cp nu r mm scale u i I it).
have hp := exprn_gt0 m cp.
rewrite !normrM (gtr0_norm cp) (gtr0_norm hp) exprMn.
apply: (le_trans (ler_wpM2l (ltW hp) (ler_wpM2l (ltW cp) high))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureTestBounds.
