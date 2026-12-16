(** OpenAI (2026), Lemma 7.2. The fixed horizontal inclusion *)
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
From Federer Require Import LinearBasis NormOpenDomainLaws FiniteNormMetricCompactness NormFiniteLinearBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureLinearJet.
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

Variables (d : nat) (e : 'I_d -> X) (he : is_basis e) (F : Hom X Y).

(** Source for [aer_failure_linear_jet]: blueprint ce:failed,
    eq:ce:physicalparameters. The horizontal inclusion is
    fixed. Bound its derivatives on the unit ball once,
    before choosing a cylinder. *)
Theorem aer_failure_linear_jet J :
    exists C, 1 <= C /\ forall A : set X,
      (forall x, A x -> norm_domain_interior NX A x) ->
      (forall x, A x -> NX x <= 1) ->
      jet A F J 1 C.
Proof.
pose K := [set x : X | NX x <= 1].
have comp := @finite_norm_metric_ball_compact R X NX gx d e he 1.
have bd := @norm_finite_linear_bounded R X Y NX NY gx gy d e he F.
have cf : norm_class gx gy setT F J.
  exact (norm_class_linear gx gy J (fun x _ => norm_full_domain_interior NX x) bd).
have [C [big high]] := @aer_inward_higher_uniform R X Y NX NY gx gy setT F K J
  comp (subsetT K) cf.
exists C; split=> // A ins small.
split; first exact (norm_class_open_restriction (subsetT A) ins cf).
move=> i ij x ax a da.
have dr := (@norm_higher_differential_local_agreement R X Y NX NY gx gy Z ev ZN law i
  setT A A F F ins (fun y ay => conj (fun _ => ay) (fun _ => I))
  (fun _ _ _ => erefl _) x ax a).2 da.
have le := high i ij x a (small _ ax) dr.
rewrite expr1n divr1.
apply: le_trans _ le.
apply: ler_peMr.
- exact (real_seminorm_nonnegative (gb i).1 _).
by apply: exprn_ege1; lra.
Qed.
End FailureLinearJet.
