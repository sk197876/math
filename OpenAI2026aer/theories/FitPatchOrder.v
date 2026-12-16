(** OpenAI (2026), Lemma 7.1. Uniform physical test errors *)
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
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import MeasureIntegralUniqueness.
From OpenAI2026aer Require Import FitPatchData.
From Federer Require Import TensorUP Hom.
From OpenAI2026aer Require Import FitBundleIntegral FitMassSuccessor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPatchOrder.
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
Variable Q : nat.

Variables (r ell : R) (y : E m).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation test := (@aer_fit_test R m 1%N).

Local Notation centre := (@aer_fit_patch_centre R m l p q a U V r ell y).
Hypothesis ep : 0 < ell.


(** Source for [aer_fit_patch_mass_order]: blueprint ce:fit.
    Only the error in the horizontal mass comparison is
    enlarged. The measured values of the tests are fixed. *)
Lemma aer_fit_patch_mass_order A B0 :
  A <= B0 -> mass ell y A -> mass ell y B0.
Proof.
move=> le test1 u tu.
have [I [J [iv jv bound]]] := test1 u tu.
exists I,J; split=> //.
exact (le_trans bound (ler_wpM2r (ltW (exprn_gt0 m ep)) le)).
Qed.

(** Source for [aer_fit_patch_centre_order]: blueprint eq:ce:moment.
    The physical height has the same positive factor
    in every test. *)
Lemma aer_fit_patch_centre_order f k A B0 :
  A <= B0 -> centre f k A -> centre f k B0.
Proof.
move=> le test1 i u tu.
have [I [iv bound]] := test1 i u tu.
exists I; split=> //.
exact (le_trans bound (ler_wpM2r (ltW (exprn_gt0 m ep)) (ler_wpM2r (ltW ep) le))).
Qed.

(** Source for [aer_fit_patch_relative]: blueprint eq:ce:moment.
    Extract the square of the relative height from the
    first moment estimate. *)
Lemma aer_fit_patch_relative f k A B0 beta b C :
  `|A*B0*beta^+2| <= C ->
  centre f k (A*(B0*(beta*b)^+2)) -> centre f k (C*b^+2).
Proof.
move=> le; apply: aer_fit_patch_centre_order.
have same : A*(B0*(beta*b)^+2) = A*B0*beta^+2*b^+2 by ring.
rewrite same.
exact (ler_wpM2r (sqr_ge0 b) (le_trans (ler_norm _) le)).
Qed.
End FitPatchOrder.
