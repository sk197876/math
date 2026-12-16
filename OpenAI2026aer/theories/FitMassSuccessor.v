(** OpenAI (2026), Lemma 7.1. Passing the mass estimate to the next scale *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassSuccessor.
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


(** Source for [aer_fit_mass_pair]: blueprint ce:fit.
    Compare the same unit test at two consecutive radii.
    The error is measured at the smaller radius. *)
Definition aer_fit_mass_pair (B : R) :=
  forall u, test u -> exists I0 I1, [ /\
    int (cut r) (fun z => u (coord y ell z)) I0,
    int (cut r) (fun z => u (coord y (ell/2) z)) I1 &
    `|I1-half^+m*I0| <= B*(ell/2)^+m ].

(** Source for [aer_fit_mass_successor]: blueprint ce:fit.
    The errors add with coefficient one after division
    by the appropriate power of the radius. *)
Theorem aer_fit_mass_successor (D B : R) :
  mass ell y D -> aer_fit_mass_pair B -> mass (ell/2) y (D+B).
Proof.
move=> prior pair u test0.
have [I [J [iv jv bound]]] := prior u test0.
have [I0 [I1 [i0 i1 le]]] := pair u test0.
have same := EFin_inj (measure_integral_unique iv i0); subst I0.
exists I1,J; split=> //.
have eq : ell/2 = half*ell by rewrite mul1r mulrC.
have ratio : (ell/2)^+m = half^+m*ell^+m by rewrite eq exprMn.
have eqn : I1-(ell/2)^+m*(Q%:R*J) =
    half^+m*(I-ell^+m*(Q%:R*J))+(I1-half^+m*I).
  by rewrite ratio; ring.
rewrite eqn mulrDl; apply: le_trans (ler_normD _ _) _.
have hp : 0 <= half by rewrite divr_ge0.
apply: lerD=> //; rewrite normrM ratio (ger0_norm (exprn_ge0 _ hp)) [D*(_*_)]mulrCA.
exact (ler_wpM2l (exprn_ge0 _ hp) bound).
Qed.

(** Source for [aer_fit_mass_relax]: blueprint ce:fit.
    The inclusion of error intervals uses only positivity
    of the current radius. *)
Lemma aer_fit_mass_relax (D B : R) :
  0 <= ell -> D <= B -> mass ell y D -> mass ell y B.
Proof.
move=> ep le prior u test0.
have [I [J [iv jv bound]]] := prior u test0.
exists I,J; split=> //.
exact (le_trans bound (ler_wpM2r (exprn_ge0 _ ep) le)).
Qed.
End FitMassSuccessor.
