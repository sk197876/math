(** OpenAI (2026), Lemma 7.2. Coordinates on the dilated graph. *)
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

Section FailureCylinder.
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

(** Source for [aer_failure_cylinder]: blueprint
    eq:ce:physicalparameters. Both projections have
    the same scaling factor. *)
Lemma aer_failure_cylinder r : F @^-1` mapped r = cylinder r.
Proof.
apply/seteqP; split=> z; rewrite /aer_cylinder /preimage /=
  /allard_similarity subr0 !linearZ /= !inner_normZ gtr0_norm // !ler_pM2l //.
Qed.

(** Source for [aer_failure_coordinates]: blueprint
    eq:ce:physicalparameters. Normalising by the current
    radius gives the same parameter as before dilation. *)
Lemma aer_failure_coordinates z : base (F z) = coord y ell z.
Proof.
rewrite /allard_similarity subr0 linearZ /= -scalerBr scalerA invfM.
by rewrite mulrAC mulVf ?(gt_eqF cp) // mul1r.
Qed.

(** Source for [aer_failure_displacement]: blueprint
    eq:ce:accept and eq:ce:moment. The vertical error
    acquires one power of the ratio. *)
Lemma aer_failure_displacement z : disp (F z) = c *: delta f z.
Proof.
have eqn : top (F z) = c *: horizontal z by rewrite /allard_similarity subr0 linearZ.
have other : bottom (F z) = c *: vertical z by rewrite /allard_similarity subr0 linearZ.
by rewrite eqn other scalerA mulVf ?(gt_eqF cp) // scale1r scalerBr.
Qed.

(** Source for [aer_failure_base_ball]: blueprint
    eq:ce:accept. The failure and the interior estimates
    are tested on corresponding balls. *)
Lemma aer_failure_base_ball z r : B Y (c* r) (top (F z)) <-> B y r (horizontal z).
Proof.
by rewrite /metric_open_ball /= !inner_metric_distanceE /allard_similarity subr0
  linearZ /= -scalerBr inner_normZ gtr0_norm // ltr_pM2l.
Qed.
End FailureCylinder.
