(** OpenAI (2026), Lemma 7.1. Changing the horizontal scale of a compact test *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormAffineDomainDifferentials.
From OpenAI2026aer Require Import GluedJet BaseDilation FitTranslate DescentScale FitFamily.
From OpenAI2026aer Require Import FailureJet FitInitialJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitTestRescale.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).


Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).


(** Source for [aer_fit_jet_scalar]: blueprint eq:ce:inverse.
    Multiplication by a scalar costs its absolute value at
    every derivative order. *)
Lemma aer_fit_jet_scalar (A : set X) (f : X -> Y) (k : nat) r C (h : R) :
  jet A f k r C -> jet A (fun x => h *: f x) k r (`|h|*C).
Proof.
move=> [cf bd]; split; first exact (norm_class_scale h cf).
move=> i ik x ax z dz.
have [F [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have eqn := @norm_higher_differential_field_scale R X Y NX NY gx gy Z ev ZN law
  A i f (F i) h (df i ik) x ax.
rewrite (norm_higher_differential_unique gx gy law dz eqn)
  (real_seminorm_scale (gb i).1) -mulrA.
exact (ler_wpM2l (normr_ge0 _) (bd _ ik _ ax _ (df i ik x ax))).
Qed.

Variables (f : X -> Y) (k : nat).

(** Source for [aer_fit_test_rescale]: blueprint eq:ce:inverse.
    When the physical horizontal length is [D] times the
    fitting radius, pull the test back to the period cube.
    Its norm of order [k] increases by the factor [D^k]. *)
Lemma aer_fit_test_rescale (D : R) :
  1 <= D -> jet setT f k 1 1 -> jet setT (fun z => f (D *: z)) k 1 (D^+k).
Proof.
move=> large reg.
have dp := lt_le_trans ltr01 large.
have lo : 0 < D^-1 by rewrite invr_gt0.
have hi : D^-1 <= 1 by rewrite -[1 in leRHS]invr1 (lef_pV2 dp ltr01).
have pre := @aer_failure_jet R X Y NX NY gx gy setT f k 1 1 (D^-1) lo reg.
rewrite invrK mulr1 in pre.
have post := @aer_fit_jet_scalar setT (fun z => D^-1 *: f (D *: z)) k
  D^-1 D^-1 D pre.
have same : (fun z => D *: (D^-1 *: f (D *: z))) = (fun z => f (D *: z))
  by apply: funext=> z; rewrite scalerA mulfV ?lt0r_neq0 // scale1r.
rewrite same (ger0_norm (ltW dp)) mulfV ?lt0r_neq0 // in post.
have room : 0 < D^-1 <= 1 by rewrite lo hi.
have pos := exprn_gt0 k dp.
have price : 1 <= D^+k*(D^-1/1)^+k.
  by rewrite divr1 -exprMn mulfV ?lt0r_neq0 // expr1n.
exact (@aer_fit_jet_enlarge R X Y NX NY gx gy setT k _ _ _ _ _
  room (ltW pos) price post).
Qed.
End FitTestRescale.
