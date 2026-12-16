(** OpenAI (2026), Lemma 7.2. The change to an isometric parametrisation *)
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

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet.
From Federer Require Import NormDifferentialArithmetic NormDifferentialSubtraction.
From OpenAI2026aer Require Import GluedJetEvaluation GluedProduct GluedJetPair
  FailureScale.
From Federer Require Import NormHigherDifferentialPostcompose ContinuousMultilinearPostcompose
  NormRegularityLinearMaps.
From OpenAI2026aer Require Import InwardAffine InwardHigher.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePreJet.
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

Variables (A : set X) (f : X -> Y) (z : X) (P : Hom X X) (B : set X).
Local Notation c := (6/5:R).
Local Notation T := (aer_inward_affine z P).
Local Notation g := (fun x => f (T x)).

(** Source for [aer_failure_pre_jet]: blueprint ce:failed,
    eq:st:centre. Allow the same bound on the change of
    parameter at every point of the fitting graph. *)
Theorem aer_failure_pre_jet J C k :
    (forall v, NX (P v) <= c* NX v) ->
    (forall x, B x -> A (T x)) ->
    jet A f J 1 C -> norm_class gx gy B g J ->
    0 <= C -> 1 <= k -> C* c^+J <= k ->
    @aer_inward_derivatives R X Y NX NY gx gy B g J k.
Proof.
move=> stretch into [cf bd] reg cn kp large i /andP[lo ij] x d hd.
have [_ [F [df _]]] := norm_class_lower ij cf.
have [_ [G [dg _]]] := norm_class_lower ij reg.
have bx : B x := norm_higher_differential_domain gx hd.
rewrite (norm_higher_differential_unique gx gy law hd (dg _ bx)).
have le := @aer_inward_higher_norm R X Y NX NY gx gy A f z P B stretch into
  i F G df dg x bx.
have high := bd _ ij _ (into _ bx) _ (df _ (into _ bx)).
rewrite expr1n divr1 in high.
have cp : 1 <= c by lra.
have first := ler_wpM2r (exprn_ge0 i (le_trans ler01 cp)) high.
have second := ler_wpM2l cn (ler_weXn2l cp ij).
apply: le_trans (le_trans le first) _.
apply: le_trans (le_trans second large) _.
suff ok h : (2 <= h)%N -> k <= k^+h.-1 by exact (ok i lo).
case: h=> [//|h] /=.
case: h=> [//|h] _; rewrite exprS.
exact (ler_peMr (le_trans ler01 kp) (exprn_ege1 h kp)).
Qed.
End FailurePreJet.
