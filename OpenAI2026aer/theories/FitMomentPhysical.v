(** OpenAI (2026), Lemma 7.1. The physical first moment over the fitting cylinder *)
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
From OpenAI2026aer Require Import FitMomentTests FitCutoffs FitIntegratedSeries FitMeasure
  FitWiener FitCharacter FitCellScale FitBump.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMomentPhysical.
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
Variable D : set (X n).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation h2 := (fun z => coord y (ell/2) z).
Hypotheses (var : allard_local_varifold V) (dw : D `<=` cylinder r)
  (md : measure_measurable mu D) (mw : measure_measurable mu (cylinder r))
  (off : forall z, cylinder r z -> ~ D z -> 74 <= N m (coord y ell z)).

Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation val0 := (@aer_fit_function R m).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation q0 := ((m+2)%N).
Local Notation d0 := ((q0+q0).+1%N).
Local Notation pi0 := (@CircularTrigonometry.half_period R).
Local Notation W := (@aer_fit_wiener R m).
Local Notation cube := (@aer_fit_cube R m).
Variables (T0 : R) (n0 : nat) (cuts : nat -> coeff) (b : coeff) (B : R)
  (f : E m -> E l) (Z : 'I_l -> coeff) (A : R).
Local Notation t := (T0*ell).
Local Notation scale := ((t^+m)^-1).
Local Notation h := (fun x : L => coord y t (pos x)).
Local Notation action := (@aer_fit_measure_action R L bundle).
Local Notation integrated := (@aer_fit_integrated R m L action h).
Local Notation z0 := (cuts 88%N).
Local Notation weight j := (fun x : L =>
  emb (scale*re (val0 z0 (h x))*(t^-1*delta f (pos x) j))).
Local Notation rho := (T0^-1).
Hypotheses (ep : 0 < ell) (large : 1 <= T0)
  (room : 4*(128*rho) < pi0) (family : @aer_fit_cutoffs R m n0 rho cuts b B)
  (inside : forall x, D (pos x) -> cube (h x))
  (moment : forall j, integrated (weight j) (Z j))
  (bound : forall j, W (-q0%:Z) (Z j) A).


(** Source for [aer_fit_moment_physical]: blueprint eq:ce:moment.
    Each test vanishes on the discarded part of the
    original cylinder. Thus the estimate uses the original
    weight with no dependence on the tangent plane. *)
Theorem aer_fit_moment_physical :
  @aer_fit_patch_centre R m l p q a U V r ell y f d0 (@aer_fit_moment_cost R m T0*A).
Proof.
move=> j u test0.
have hm := measure_restrict_is_measure var.1 (pos @^-1` D).
have carried : bundle (~` (pos @^-1` D)) = 0%E.
  have nil : (pos @^-1` D) `&` (~` (pos @^-1` D)) = set0.
    by apply/seteqP; split=> x // [in0 no]; exact (no in0).
  by rewrite /measure_restrict nil (measure_empty var.1).
have [I [iv le]] := @aer_fit_moment_tests R L m bundle (pos @^-1` D) hm carried
  T0 ell n0 cuts b B h (fun x => delta f (pos x) j) ep large room family inside
  (Z j) A u (moment j) (bound j) test0.
have dp := lt_le_trans ltr01 large.
have same : (fun x => delta f (pos x) j*u (T0 *: h x)) =
    (fun x => delta f (pos x) j*u (coord y ell (pos x))).
  apply: funext=> x.
  by rewrite (@aer_fit_cell_position R m T0 ell y dp ep (horizontal (pos x))).2.
rewrite same in iv.
exists I; split; last exact le.
apply: (@aer_fit_bundle_extend R n m U V var D (cylinder r) dw md mw
  (fun z => delta f z j*u (coord y ell z)) I _ iv)=> z cz dz.
by rewrite (test0.2 _ (@off z cz dz)) mulr0.
Qed.
End FitMomentPhysical.
