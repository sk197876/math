(** OpenAI (2026), Lemma 7.1. Tests and estimates at a fitting scale *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPatchData.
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


(** Source for [aer_fit_test]: blueprint ce:fit.
    Work on the base in units of the fitting radius. The
    support stays strictly inside the region of height
    control. *)
Definition aer_fit_test (k : nat) (u : E m -> R) :=
  scalar setT u k 1 1 /\ forall z, 74 <= N m z -> u z = 0.

(** Source for [aer_fit_patch_mass]: blueprint ce:fit.
    The mass estimate selects the integer using horizontal
    projection. The comparison integral is in the rescaled
    base coordinates. *)
Definition aer_fit_patch_mass (r ell : R) (y : E m) (D : R) :=
  forall u, aer_fit_test 1%N u ->
    exists I J, [ /\ int (cut r) (fun z => u (coord y ell z)) I,
      int HT u J & `|I-ell^+m*(Q%:R*J)| <= D*ell^+m ].

(** Source for [aer_fit_patch_centre]: blueprint eq:ce:moment.
    Test each component of the displacement separately.
    Keep the measure in the original coordinates. The extra
    factor of the radius removes the scaling of the height. *)
Definition aer_fit_patch_centre (r ell : R) (y : E m) (f : fn) (k : nat) (D : R) :=
  forall i : 'I_l, forall u, aer_fit_test k u ->
    exists I, int (cut r) (fun z => delta f z i*u (coord y ell z)) I /\
      `|I| <= D*ell*ell^+m.

Variable frame : mk2_8_2_projections T p q.
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).

(** Source for [aer_fit_patch_data]: blueprint ce:fit,
    eq:ce:accept and eq:ce:moment. The initial cylinder has
    radius [r], the initial fitting scale is [s], and the
    current scale is [ell]. The parameter [M] is the height
    tolerance at the initial scale in units of that scale. *)
Definition aer_fit_patch_data (r s ell M C0 : R) (j J k : nat) (y : E m) (f : fn) :=
  let b := M*(ell/s)^+j.-1 in
  [ /\ jet (B y (80*ell)) f J s (C0*M*s),
    minimal (B y (80*ell)) f,
    (forall z, measure_support mu z -> cylinder r z ->
      B y (76*ell) (horizontal z) -> N l (delta f z) <= C0*b*ell),
    aer_fit_patch_mass r ell y (C0*M) &
    aer_fit_patch_centre r ell y f k (C0*b^+2) ].
End FitPatchData.
