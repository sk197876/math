(** OpenAI (2026), Lemma 7.1. The accepted height and the witness to failure *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitAcceptance.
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


(** Source for [aer_fit_accept]: blueprint ce:fit, eq:ce:accept.
    In physical coordinates the support is restricted to the
    initial cylinder. The threshold absorbs the initial dilation. *)
Definition aer_fit_accept (d : nat) (y : X m) (f : fn) :=
  forall z, measure_support mu z -> cylinder z ->
    B y (64*radius d) (horizontal z) -> height f z <= threshold d.

(** Source for [aer_fit_failure]: blueprint ce:fit,
    eq:ce:accept. The failure yields a support point with
    a strict inequality in the opposite direction. *)
Lemma aer_fit_failure d y f :
  ~ aer_fit_accept d y f ->
  exists z, [ /\ measure_support mu z, cylinder z,
    B y (64*radius d) (horizontal z) & threshold d < height f z ].
Proof.
move=> fail; apply: contrapT=> out.
apply: fail=> z sz cz bz.
rewrite leNgt; apply/negP=> high.
by apply: out; exists z.
Qed.

Hypothesis frame : mk2_8_2_projections T p q.

(** Source for [aer_fit_ball]: blueprint ce:new-typical,
    eq:ce:cone. The cylinder contains the ambient ball. *)
Lemma aer_fit_ball : ball r `<=` cylinder.
Proof.
move=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE=> low.
have [first second] := menne_projection_contract (mk2_8_2_projections_menne frame) (z-a).
exact (conj (le_trans first (ltW low)) (le_trans second (ltW low))).
Qed.

(** Source for [aer_fit_same_base]: blueprint ce:center,
    eq:ce:geometry. The support point and its testing centre
    have the same horizontal base. *)
Lemma aer_fit_same_base d z f :
  0 < radius d -> aer_fit_accept d (horizontal z) f ->
  ball r z -> measure_support mu z -> height f z <= threshold d.
Proof.
move=> rp test bz sz.
have cz : cylinder z := aer_fit_ball bz.
apply: (@test z sz cz).
by rewrite /metric_open_ball /= mdistxx mulr_gt0.
Qed.

(** Source for [aer_fit_predecessor]: blueprint ce:fit.
    Before recentering at the next scale, the test radius is
    128 times the new radius. *)
Lemma aer_fit_predecessor d y f :
  aer_fit_accept d y f -> forall z, measure_support mu z -> cylinder z ->
    B y (128*radius d.+1) (horizontal z) ->
    height f z <= (2^+j0*M)*(radius d.+1)^+j0.
Proof.
move=> old z sz cz.
have twice : 2*radius d.+1 = radius d.
  by rewrite aer_scale_radius_step mulrC divfK // pnatr_eq0.
have rad : 128*radius d.+1 = 64*radius d.
  have mul : (128:R) = 64*2 by rewrite -natrM.
  by rewrite mul -mulrA twice.
rewrite rad=> bz.
have same : 2^+j0*M*(radius d.+1)^+j0 = threshold d
  by rewrite [2^+_*M]mulrC -mulrA -exprMn twice.
by rewrite same; exact (old _ sz cz bz).
Qed.
End FitAcceptance.
