(** OpenAI (2026), Lemma 7.1. Quadratic Taylor estimates for the higher derivatives *)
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

Section FitLayerTaylor.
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


(** Source for [aer_fit_layer_taylor]: blueprint eq:ce:inverse.
    Subtract the tangent map and estimate the remainder on
    the closed ball with radius equal to the increment. *)
Lemma aer_fit_layer_taylor i (u : {ffun 'I_i -> X}) x h :
  (i.+2 <= k)%N ->
  NY (ev i u (F i (x+h))-ev i u (F i x)-ev i.+1 (arg i u h) (F i.+1 x)) <=
    price i u*NX h*NX h.
Proof.
move=> ik.
have low := ltnW ik.
have pos : 0 <= price i u.
  apply: mulr_ge0 cp _; apply: prodr_ge0=> t _; exact (real_seminorm_nonnegative gx.1 _).
have hp := real_seminorm_nonnegative gx.1 h.
have [D [dx value]] := @aer_fit_layer_derivative R X Y NX NY gx gy f k F df i u x low.
pose B := [set z : X | NX (z-x) <= NX h].
pose g z := ev i u (F i z)-D z.
have bx : B x by rewrite /B /= subrr (real_seminorm_zero gx.1).
have bh : B (x+h) by rewrite /B /= addrAC subrr add0r.
have convex := @norm_ball_inner_convex R X NX gx x (NX h).
have dd z (bz : B z) : exists P : H,
    has_norm_differential NX NY setT g z P /\
    forall w, NY (P w) <= price i u*NX h*NX w.
  have [A [dz eqn]] := @aer_fit_layer_derivative R X Y NX NY gx gy f k F df i u z low.
  have lin := norm_differential_linear gx gy (norm_differential_interior dz)
    (norm_differential_bounded dx).
  exists (A-D); split; first exact (norm_differential_subtract gx gy dz lin).
  move=> w; rewrite (linB (hom_eval_linear _)) eqn value.
  have estimate := @aer_fit_layer_slope R X Y NX NY gx gy f k C F
    cp reg df i u z x w ik.
  exact (le_trans estimate (ler_wpM2r (real_seminorm_nonnegative gx.1 _)
    (ler_wpM2l pos bz))).
have le := @norm_differential_convex_bound R X Y NX NY gx gy setT B g
  (price i u*NX h) convex (mulr_ge0 pos hp) dd _ _ bh bx.
have eqn : g (x+h)-g x =
    ev i u (F i (x+h))-ev i u (F i x)-D h.
  have delta : D (x+h)-D x = D h by rewrite (linD (hom_linear _)) addrAC subrr add0r.
  by rewrite /g opprD addrACA -(opprD (D (x+h))) delta.
by rewrite eqn value [x+h-x]addrAC subrr add0r in le.
Qed.

(** Source for [aer_fit_layer_coordinate]: blueprint eq:ce:inverse.
    Along a unit coordinate vector the multiplier is the
    ordinary derivative of the restricted function. *)
Lemma aer_fit_layer_coordinate i (u : {ffun 'I_i -> X}) a x t :
  (i.+2 <= k)%N -> NX a = 1 -> 0 <= t ->
  NY (ev i u (F i (x+t *: a))-ev i u (F i x)-
    t *: ev i.+1 (arg i u a) (F i.+1 x)) <= price i u*t^+2.
Proof.
move=> ik unit tp.
have [D [_ value]] := @aer_fit_layer_derivative R X Y NX NY gx gy f k F df i u x (ltnW ik).
have le := aer_fit_layer_taylor u x (t *: a) ik.
by rewrite -value (linZ (hom_linear _)) value (real_seminorm_scale gx.1)
  unit mulr1 (ger0_norm tp) -mulrA -expr2 in le.
Qed.
End FitLayerTaylor.
