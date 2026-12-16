(** OpenAI (2026), Lemma 7.1. A fixed evaluation of the higher differentials of a test *)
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
From OpenAI2026aer Require Import OperatorCalculus GluedJet GluedJetEvaluation.
From Federer Require Import InnerConvex InnerNormDifferential NormConvexHullDiameter
  NormDifferentialSubtraction NormDifferentialConvexBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitLayer.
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


(** Source for [aer_fit_layer_bound]: blueprint eq:ce:inverse.
    Evaluate a bounded differential on an arbitrary tuple. *)
Lemma aer_fit_layer_bound i (u : {ffun 'I_i -> X}) z :
  (i <= k)%N -> NY (ev i u (F i z)) <= price i u.
Proof.
move=> ik.
have bd := reg.2 i ik z I _ (@df i ik z).
rewrite expr1n divr1 in bd.
have nz : 0 <= \prod_(t<i) NX (u t)
  by apply: prodr_ge0=> t _; exact (real_seminorm_nonnegative gx.1 _).
exact (le_trans (multilinear_operator_bound
  (continuous_multilinear_norm_laws (law i) _) u) (ler_wpM2r nz bd)).
Qed.

(** Source for [aer_fit_layer_derivative]: blueprint eq:ce:inverse.
    The next differential supplies the derivative of each evaluation. *)
Lemma aer_fit_layer_derivative i (u : {ffun 'I_i -> X}) z :
  (i.+1 <= k)%N -> exists D : H,
    has_norm_differential NX NY setT (layer i u) z D /\
    forall v, D v = ev i.+1 (arg i u v) (F i.+1 z).
Proof.
move=> ik.
exact (@aer_glued_evaluation_differential R X Y NX NY gx gy setT f
  i (F i) (F i.+1 z) z u (fun a _ => @df _ (ltnW ik) a) (@df _ ik z)).
Qed.

(** Source for [aer_fit_layer_distance]: blueprint eq:ce:inverse.
    Bound the next differential along a line segment and
    apply the convex domain estimate. *)
Lemma aer_fit_layer_distance i (u : {ffun 'I_i -> X}) x y :
  (i.+1 <= k)%N ->
  NY (ev i u (F i x)-ev i u (F i y)) <= price i u*NX (x-y).
Proof.
move=> ik.
have pos : 0 <= price i u.
  apply: mulr_ge0 cp _; apply: prodr_ge0=> t _; exact (real_seminorm_nonnegative gx.1 _).
have convex : @is_inner_convex R X setT by move=> a b _ _ t _ _.
apply: (@norm_differential_convex_bound R X Y NX NY gx gy setT setT
  (layer i u) (price i u) convex pos _ x y I I)=> z _.
have [D [dz eqn]] := aer_fit_layer_derivative u z ik.
exists D; split=> // v.
rewrite eqn; have le := aer_fit_layer_bound (arg i u v) z ik.
by rewrite aer_glued_arguments_product mulrA in le.
Qed.

(** Source for [aer_fit_layer_slope]: blueprint eq:ce:inverse.
    Use the same estimate with one additional vector. *)
Lemma aer_fit_layer_slope i (u : {ffun 'I_i -> X}) x y w :
  (i.+2 <= k)%N ->
  NY (ev i.+1 (arg i u w) (F i.+1 x)-ev i.+1 (arg i u w) (F i.+1 y)) <=
    price i u*NX (x-y)*NX w.
Proof.
move=> ik.
have le := aer_fit_layer_distance (arg i u w) x y ik.
by rewrite aer_glued_arguments_product mulrA mulrAC in le.
Qed.
End FitLayer.
