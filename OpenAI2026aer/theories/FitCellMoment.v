(** OpenAI (2026), Lemma 7.1. The two moment estimates for the corrected graph *)
From mathcomp Require Import all_boot all_order all_algebra finmap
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
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws
  ComplexScalarCoordinateBounds CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitCutoffs FitIntegratedSeries FitMeasure
  FitWiener FitCharacter FitCellScale FitBump.
From Federer Require Import NormDifferentialUP NormClassOneUP NormRegularity
  RadonCompactRestriction RadonBorelRegularity.
From OpenAI2026aer Require Import FitAlgebra FitMomentPatch FitMomentRegularity FitBundleFields
  FitCylinder FailureWindow FitPairPatch.
From OpenAI2026aer Require Import FitMomentBundle FitMomentOrder FitMomentTests
  FitMomentPhysical FitPatchOrder FitRingCorrection FitCellGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellMoment.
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
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation scalar := (@aer_glued_jet R (E m) R^o (N m) abs (GN m) ga).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation cylinder r := (@aer_cylinder R m l a p q r).
Local Notation cut r := (measure_restrict mu (cylinder r)).
Local Notation coord y ell z := (ell^-1 *: (horizontal z-y)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Variable Q : nat.

Variables (r ell : R) (y : E m).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation half := (1/2:R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).

Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation val0 := (@aer_fit_function R m).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation q0 := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation sub a0 b0 := (fun k => a0 k-b0 k).
Local Notation D := (@aer_failure_carrier R m l p q (p a+y) (q a) (120*ell) r).
Local Notation part := (pos @^-1` D).
Local Notation bundle := (measure_restrict V part).
Variables (T0 : R) (c : E m -> R) (n0 : nat) (cuts : nat -> coeff) (bump : coeff) (B : R)
  (f : E m -> E l) (Z : 'I_l -> coeff) (u a0 e0 : coeff)
  (mass0 U0 A H X0 Y0 : R).
Local Notation z := (cuts 88%N).
Local Notation t := (T0*ell).
Local Notation scale := ((t^+m)^-1).
Local Notation h := (fun x : L => (coord y t (pos x) : X m)).
Local Notation v := (fun x : L => (t^-1 *: delta f (pos x) : E l)).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation base := (fun x : L => horizontal (pos x)).
Local Notation vert := (fun x : L => vertical (pos x)).
Local Notation core := [set x : L | N l (vert x) <= r].
Local Notation weight := (fun x : L => emb (scale*c (h x))).
Local Notation height j := (fun x : L => emb (scale*re (val0 z (h x))*v x j)).
Variables (beta b C0 : R).
Local Notation amp := (beta*b).
Local Notation rho := (T0^-1).
Local Notation k0 := ((m+2)+(m+2))%N.+1.
Local Notation pi0 := (@CircularTrigonometry.half_period R).
Local Notation cube := (@aer_fit_cube R m).
Hypotheses (ep : 0 < ell) (large : 1 <= T0) (room : 4*(128*rho) < pi0)
  (family : @aer_fit_cutoffs R m n0 rho cuts bump B)
  (bp : 0 <= b) (test0 : `|@aer_fit_moment_cost R m T0*Y0*beta^+2| <= C0)
  (dw : D `<=` cylinder r) (md : measure_measurable mu D)
  (mw : measure_measurable mu (cylinder r))
  (off : forall z0, cylinder r z0 -> ~ D z0 -> 74 <= N m (coord y ell z0)).
Hypotheses (var : allard_local_varifold V) (cd : compact D) (gu : D `<=` U)
  (total : bundle setT = mass0%:E)
  (cf : norm_class (GN m) (GN l) setT f 1%N) (zc : W q0 z B)
  (uc : W (-q0) u U0) (src : integrated weight u)
  (ac : W q0 a0 A) (ec : W q0 e0 H) (inv : mul z (mul a0 e0) = z)
  (low : W (-q0) (mul z (sub u a0)) (X0*amp))
  (moment : forall j, integrated (height j) (Z j))
  (gain : forall j, W (-q0) (Z j) (Y0*amp^+2)).

(** Source for [aer_fit_cell_moment]: blueprint eq:ce:moment
    and eq:ce:overlap. The same residual gives the
    estimate for compact tests in physical coordinates
    and for the modulations used to compare two fits. *)
Theorem aer_fit_cell_moment :
  @aer_fit_patch_centre R m l p q a U V r ell y f k0 (C0*b^+2) /\
  @aer_fit_pair_patch R L m V l base vert core T0 c z U0 A H
    ( `|X0*beta|*b) ( `|2^+(m+2)*Y0*beta^+2|*b^+2) y ell f.
Proof.
have dp := lt_le_trans ltr01 large.
have rp : 0 < rho by rewrite invr_gt0.
have inner : 128*rho < pi0.
  apply: le_lt_trans _ room.
  by rewrite -[leLHS]mul1r ler_pM2r ?mulr_gt0 ?ltr0n // ler1n.
have inside x (dx : D (pos x)) : cube (h x).
  apply: (@aer_fit_ring_cube R m rho rp inner).
  rewrite (@aer_fit_cell_radius R m T0 ell y dp ep).
  have loc := (@aer_fit_cell_location R m l p q a r ell T0 y ep dp (pos x) dx).1.
  apply: le_trans loc _; by rewrite ler_pM2r // ler_nat.
have int0 j : integrated (fun x => emb (scale*re (val0 z (h x))*(t^-1*delta f (pos x) j)))
    (Z j).
  have coord0 (v0 : E l) : (t^-1 *: v0) j = t^-1 * v0 j by rewrite ffunE.
  have eqn : height j =
      (fun x => emb (scale*re (val0 z (h x))*(t^-1*delta f (pos x) j))).
    by apply: funext=> x; rewrite coord0.
  by rewrite -eqn; exact (moment j).
split.
- have est := @aer_fit_moment_physical R m l p q a U V r ell y D var dw md mw off
    T0 n0 cuts bump B f Z (Y0*amp^+2) ep large room family inside int0 gain.
  exact (@aer_fit_patch_relative R m l p q a U V r ell y ep f k0
    (@aer_fit_moment_cost R m T0) Y0 beta b C0 test0 est).
have est := @aer_fit_moment_bundle R m l p q a U V r ell y T0 c z B f Z u a0 e0
  mass0 U0 A H (X0*amp) (Y0*amp^+2) var cd gu total cf zc uc src ac ec inv low
  moment gain.
exact (@aer_fit_moment_relative R L m V l base vert core T0 c z U0 A H y ell f
  beta b X0 Y0 bp est).
Qed.
End FitCellMoment.
