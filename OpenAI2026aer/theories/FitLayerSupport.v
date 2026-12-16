(** OpenAI (2026), Lemma 7.1. Repeated directions and support of the differentiated test *)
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
From OpenAI2026aer Require Import OperatorCalculus GluedJet GluedJetEvaluation FitLayer.
From Federer Require Import InnerConvex InnerNormDifferential NormConvexHullDiameter
  NormDifferentialSubtraction NormDifferentialConvexBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitLayerSupport.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Local Notation H := (Hom X Y).
Local Notation J := (Hom X H).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).

Local Notation arg a u v := (@multilinear_successor_arguments X a u v).
Local Notation empty := [ffun _ : 'I_0 => (0:X)].
Variables (f : X -> Y) (k : nat) (C : R).
Variable F : forall i, X -> Z i.
Hypotheses (cp : 0 <= C) (reg : jet setT f k 1 C)
  (df : forall i, (i <= k)%N -> forall z, HD setT f i z (F i z)).
Local Notation layer i u := (fun z => ev i%N u (F i%N z)).
Local Notation price i u := (C*(\prod_(j<i) NX (u j))).


(** Source for [aer_fit_pure_tuple]: blueprint eq:ce:inverse.
    Form the tuple by successively appending the same direction. *)
Fixpoint aer_fit_pure_tuple (v : X) i : {ffun 'I_i -> X} :=
  match i as j return {ffun 'I_j -> X} with
  | 0%N => empty
  | j.+1 => arg j (aer_fit_pure_tuple v j) v
  end.
Local Notation tuple := aer_fit_pure_tuple.

(** Source for [aer_fit_pure_product]: blueprint eq:ce:inverse.
    A repeated unit vector contributes the factor one. *)
Lemma aer_fit_pure_product (v : X) i : NX v = 1 ->
  (\prod_(t<i) NX (tuple v i t)) = 1.
Proof.
move=> unit; elim: i=> [|i ih]; first by rewrite big_ord0.
by rewrite /= aer_glued_arguments_product ih unit mul1r.
Qed.

(** Source for [aer_fit_pure_value]: blueprint eq:ce:inverse.
    At order zero the evaluation is the original function. *)
Lemma aer_fit_pure_value v x : ev 0%N (tuple v 0%N) (F 0%N x) = f x.
Proof. exact (@df 0%N (leq0n _) x).2. Qed.

(** Source for [aer_fit_pure_support]: blueprint eq:ce:inverse.
    Differentiation does not enlarge the support. Restrict
    the differential to the open set on which the preceding
    layer vanishes. *)
Theorem aer_fit_pure_support (v : X) (A : set X) :
  (forall z, A z -> norm_domain_interior NX A z) ->
  (forall z, A z -> f z = 0) ->
  forall i, (i <= k)%N -> forall z, A z ->
    ev i (tuple v i) (F i z) = 0.
Proof.
move=> inside off.
elim=> [|i ih] ik z az; first by rewrite aer_fit_pure_value off.
have [D [dz eqn]] := @aer_fit_layer_derivative R X Y NX NY gx gy
  f k F df i (tuple v i) z ik.
have same := norm_differential_restrict (fun _ _ => I) (inside _ az) dz.
have nil := norm_differential_domain_agreement gx (ih (ltnW ik)) same.
have unique := norm_differential_unique gx gy nil
  (norm_differential_constant gx gy 0 (inside _ az)).
change (ev i.+1 (arg i (tuple v i) v) (F i.+1 z) = 0).
by rewrite -(eqn v) unique (lin0 (hom_eval_linear _)).
Qed.

(** Source for [aer_fit_pure_bound]: blueprint eq:ce:inverse.
    The original jet bounds the pure directional derivatives
    with no loss in order. *)
Lemma aer_fit_pure_bound v i z : NX v = 1 -> (i <= k)%N ->
  NY (ev i (tuple v i) (F i z)) <= C.
Proof.
move=> unit ik.
have le := @aer_fit_layer_bound R X Y NX NY gx gy f k C F reg df i (tuple v i) z ik.
by rewrite (aer_fit_pure_product i unit) mulr1 in le.
Qed.
End FitLayerSupport.
