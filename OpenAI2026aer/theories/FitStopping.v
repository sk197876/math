(** OpenAI (2026), Lemma 7.1. The two uses of the stopping rule *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStopping.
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
Variables (r s M : R) (j0 : nat).
Local Notation cylinder := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation fn := (E m -> E l).
Local Notation ball u := (@metric_open_ball R (X n) a u).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation height f z := (N l (vertical z-f (horizontal z))).
Local Notation threshold d := (M*(radius d)^+j0).
Variables (Q0 : nat) (a0 b0 c B0 : R).
Local Notation bad := (@aer_cylinder R m l a p q r `\` @aer_density_stratum R n m U V Q0).
Local Notation pairs := (@aer_inward_failed_pairs R n m U V T horizontal bad j0 a0 b0 c B0).
Local Notation patch := (@aer_inward_failed_patch R n m U V T horizontal bad j0 a0 b0 c B0).
Local Notation accept := (@aer_fit_accept R m l p q a U V r s M j0).
Local Notation family := (nat -> X m -> fn).
Variable valid : nat -> X m -> fn -> Prop.
Variable F : family.
Local Notation fail := (@aer_fit_failures R m l s accept F).
Local Notation tent := (aer_tent fail).
Hypotheses (sp : 0 < s) (scales : @aer_fit_scales R m l s valid accept F).


(** Source for [aer_fit_failed_pairs]: blueprint ce:failed.
    Apply the separation estimate to the graph at the first
    failed scale. All earlier tests were successful. *)
Theorem aer_fit_failed_pairs :
  (forall d y f, N m y <= s -> valid d y f -> ~ accept d y f ->
    forall w, N m (y-w) < 30*radius d -> patch w (radius d)) ->
  pairs fail.
Proof.
move=> separate y ell [low [d [eqn old failed]]].
change (ell = radius d) in eqn; rewrite eqn.
split; first exact (andP (@aer_fit_radius R s sp d)).1.
exact (separate _ _ _ low (@scales _ low _ old) failed).
Qed.

(** Source for [aer_fit_constructed]: blueprint ce:center.
    A centre selected by the partition has both the estimates
    for a constructed fit and the stronger height estimate from
    the successful test. *)
Lemma aer_fit_constructed x d :
  N m x <= s -> tent x <= radius d/2 ->
  valid d x (F d x) /\ accept d x (F d x).
Proof.
move=> low short.
have old := @aer_fit_active R m l s accept F sp x d low short.
split; last exact (old _ (leqnn _)).
apply: (@scales x low d)=> b bd; exact (old _ (ltnW bd)).
Qed.

Hypothesis frame : mk2_8_2_projections T p q.

(** Source for [aer_fit_accepted_height]: blueprint ce:center,
    eq:ce:geometry. The stronger height estimate holds at a
    support point if the tent is small at its horizontal base. *)
Theorem aer_fit_accepted_height d z :
  ball r z -> measure_support mu z -> N m (horizontal z) <= s ->
  tent (horizontal z) <= radius d/2 ->
  height (F d (horizontal z)) z <= threshold d.
Proof.
move=> bz sz low short.
have [_ yes] := aer_fit_constructed low short.
exact (@aer_fit_same_base R m l T p q a U V r s M j0 frame d z _
  (andP (@aer_fit_radius R s sp d)).1 yes bz sz).
Qed.
End FitStopping.
