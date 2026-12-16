(** OpenAI (2026), Lemma 7.1. Removal of the smaller cylinder in the mass comparison *)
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

Section FitMassPhysical.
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
Local Notation half := (1/2:R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).
Variable D : set (X n).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation h2 := (fun z => coord y (ell/2) z).
Hypotheses (var : allard_local_varifold V) (dw : D `<=` cylinder r)
  (md : measure_measurable mu D) (mw : measure_measurable mu (cylinder r))
  (off : forall z, cylinder r z -> ~ D z -> 74 <= N m (coord y ell z)).


(** Source for [aer_fit_half_coordinate]: blueprint ce:fit.
    Only the denominator of the base coordinate changes
    between the two scales. *)
Lemma aer_fit_half_coordinate z : half *: h2 z = coord y ell z.
Proof.
have eqn : half*(ell/2)^-1 = ell^-1.
  by rewrite invfM invrK mul1r mulrCA mulVf // mulr1.
by rewrite scalerA eqn.
Qed.

(** Source for [aer_fit_mass_physical]: blueprint ce:fit.
    Both tests vanish on the discarded part of the cylinder.
    The second uses twice the base coordinate of the first. *)
Theorem aer_fit_mass_physical B :
  (forall u, test u -> exists I0 I1, [ /\
    int bundle (fun x => u (half*:h2 (pos x))) I0,
    int bundle (fun x => u (h2 (pos x))) I1 &
    `|I1-half^+m*I0| <= B*(ell/2)^+m ]) ->
  @aer_fit_mass_pair R m l p q a U V r ell y B.
Proof.
move=> prior u test0.
have [I0 [I1 [i0 i1 le]]] := prior u test0.
have local := @aer_fit_bundle_extend R n m U V var D (cylinder r) dw md mw.
exists I0,I1; split=> //.
- have same : (fun x => u (half*:h2 (pos x))) = (fun x => u (coord y ell (pos x)))
    by apply: funext=> x; rewrite aer_fit_half_coordinate.
  rewrite same in i0.
  have nil z cz dz := test0.2 _ (@off z cz dz).
  exact ((local (fun z => u (coord y ell z)) I0 nil) i0).
have nil z (cz : cylinder r z) (dz : ~ D z) : u (h2 z) = 0.
  apply: test0.2; apply: le_trans (@off z cz dz) _.
  rewrite -aer_fit_half_coordinate inner_normZ.
  have hp : `|half| <= 1 by rewrite ger0_norm; lra.
  by apply: le_trans (ler_wpM2r (inner_norm_nonnegative (IP m) _) hp) _; rewrite mul1r.
exact ((local (fun z => u (h2 z)) I1 nil) i1).
Qed.
End FitMassPhysical.
