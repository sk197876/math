(** OpenAI (2026), Lemma 7.2. The assertion used at the first failed scale *)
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
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial FitPatchData.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitFailedEstimate.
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
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q).
Local Notation cyl r := (@aer_cylinder R m l a p q r).
Local Notation bad r := (cyl r `\` @aer_density_stratum R n m U V Q).
Local Notation patch r := (@aer_inward_failed_patch R n m U V T horizontal (bad r)).
Local Notation delta f z := (vertical z-f (horizontal z)).


(** Source for [aer_fit_failed_estimate]: blueprint ce:failed.
    The order [J] is chosen before the exponent [j]. The
    charge is fixed before the choice of cylinder, and the
    initial scale may be decreased after the choice of [M].
    The failed patch is measured in the original coordinates. *)
Definition aer_fit_failed_estimate :=
  exists J0 : nat, forall (J j k : nat) (C0 : R),
    (J0 <= J)%N -> (6 <= J)%N -> (J+4 < j)%N -> (m+4 <= j)%N -> 0 < C0 ->
    exists M0 : R, 0 < M0 /\ forall M, 0 < M <= M0 ->
    exists c s0 : R, [ /\ 0 < c, 0 < s0 &
      forall r s, r = 512*s -> 0 < s <= s0 -> start M r ->
        exists a0 b0 D : R, [ /\ 0 < a0 <= 1, 0 < b0, 0 < D &
          forall ell y f, 0 < ell <= s -> N m y <= s ->
            data r s ell M C0 j J k y f ->
            (exists z, [ /\ measure_support mu z, cyl r z,
              B y (64*ell) (horizontal z) &
              M*(ell/s)^+j.-1*ell < N l (delta f z) ]) ->
            forall w, N m (y-w) < 30*ell -> patch r j a0 b0 c D w ell ] ].
End FitFailedEstimate.
