(** Federer (1969), 5.2.4, p. 538, Taylor expansion along the
    segment joining a point of the open ball to its centre. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom RealNormUP NormClassOneUP NormDifferentialUP
  ContinuousMultilinearUP NormHigherDifferentialUP
  NormHigherCurveDerivativeUP NormHigherDifferentialAlongLine NormCurveTaylorIntegral
  ScalarTaylorWeights NormedStieltjesUP NormedStieltjesLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SobolevTaylorLine.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variable Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).

(** Source for [sobolev_taylor_line_integral]: supporting lemma for
    Federer 5.2.4, p. 538, first display and its following line.
    Taylor's formula of 3.1.11 gives a polynomial through degree
    N-1 and a remainder integrating the N-th differential.
    The integrator is the identity, so this is the Riemann form
    of the segment integral. *)
Theorem sobolev_taylor_line_integral (A : X -> Prop) (f : X -> Y)
    (D : forall i, X -> Z i) (a v : X) k :
  (forall i, (i <= k.+1)%N -> forall x, A x ->
    has_norm_higher_differential NX ev ZN A f i x (D i x)) ->
  norm_class_zero NX (@ZN k.+1) A (D k.+1) ->
  (forall t : R, 0 <= t <= 1 -> A (a + t *: v)) ->
  has_normed_stieltjes_integral NY
    (fun t => scalar_taylor_weight k t *:
      @ev k.+1 [ffun _ : 'I_k.+1 => v] (D k.+1 (a + t *: v)))
    (fun t => t) 0 1
    (f (a + v) - \sum_(i < k.+1) ((i`!)%:R)^-1 *:
      @ev i [ffun _ : 'I_i => v] (D i a)).
Proof.
move=> hD hC hSeg.
pose B t := A (a + t *: v).
pose F := @higher_line_coefficient R X Y Z ev D a v.
have hF i (hi : (i <= k)%N) t (ht : B t) :
    has_norm_differential (fun s : R^o => `|s|) NY B (F i) t
      (scalar_coefficient_linear_map (F i.+1 t)).
  apply: (@higher_line_coefficient_derivative R X Y NX NY hNX hNY
    Z ev ZN hZ A f D a v i _ _ t ht).
  - exact: hD i (leq_trans hi (leqnSn _)).
  - exact: hD i.+1 hi.
have hTop := @higher_line_coefficient_continuous R X Y NX NY hNX hNY
  Z ev ZN hZ A D a v k.+1 hC.
have hi := norm_curve_taylor_integral hNY hSeg hF hTop.
have hFone : F 0%N 1 = f (a + v).
  have h1 : 0 <= (1 : R) <= 1 by rewrite ler01 lexx.
  have hh := @higher_line_coefficient_zero R X Y NX Z ev ZN A f D a v 1
    (hD 0%N (leq0n _) _ (hSeg 1 h1)).
  by rewrite scale1r in hh.
have hSum : (\sum_(i < k.+1) ((i`!)%:R)^-1 *: F i 0) =
    \sum_(i < k.+1) ((i`!)%:R)^-1 *:
      @ev i [ffun _ : 'I_i => v] (D i a).
  apply: eq_bigr=> i _; by rewrite /F /higher_line_coefficient scale0r addr0.
by rewrite hFone hSum in hi.
Qed.
End SobolevTaylorLine.
