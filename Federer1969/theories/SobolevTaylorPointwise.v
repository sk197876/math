(** Federer (1969), 5.2.4, p. 538, the pointwise Taylor bound
    before integration over the ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom RealNormUP NormClassOneUP
  ContinuousMultilinearUP NormHigherDifferentialUP
  NormedStieltjesUP ScalarTaylorWeights
  SobolevTaylorLine SobolevTaylorMajorant.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [sobolev_taylor_pointwise_bound]: supporting inequality
    for the first three displays of the proof of Federer 5.2.4, p. 538.
    The exact polynomial Taylor terms and any scalar integral majorant
    of the norm of the remainder bound the norm at the endpoint. *)
Lemma sobolev_taylor_pointwise_bound (R : realType)
    (X Y : lmodType R) (NX : X -> R) (NY : Y -> R)
    (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    (Z : nat -> lmodType R)
    (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y)
    (ZN : forall i, Z i -> R)
    (hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i))
    (A : X -> Prop) (f : X -> Y) (D : forall i, X -> Z i) (a v : X)
    (k : nat) (P : 'I_k.+1 -> R) (W : R -> R^o) (w : R) :
  (forall i, (i <= k.+1)%N -> forall x, A x ->
    has_norm_higher_differential NX ev ZN A f i x (D i x)) ->
  norm_class_zero NX (@ZN k.+1) A (D k.+1) ->
  (forall t : R, 0 <= t <= 1 -> A (a + t *: v)) ->
  (forall i : 'I_k.+1,
    NY (((i`!)%:R)^-1 *: @ev i [ffun _ : 'I_i => v] (D i a)) <= P i) ->
  (forall t : R, 0 <= t <= 1 ->
    NY (scalar_taylor_weight k t *:
      @ev k.+1 [ffun _ : 'I_k.+1 => v] (D k.+1 (a + t *: v))) <= W t) ->
  has_normed_stieltjes_integral (fun x : R^o => `|x|) W id 0 1 w ->
  NY (f (a + v)) <= (\sum_(i < k.+1) P i) + w.
Proof.
move=> hD hTop hSeg hP hW hI.
pose T (i : 'I_k.+1) :=
  ((i`!)%:R)^-1 *: @ev i [ffun _ : 'I_i => v] (D i a).
pose S := \sum_(i < k.+1) T i.
have hR := @sobolev_taylor_line_integral R X Y NX NY hNX hNY
  Z ev ZN hZ A f D a v k hD hTop hSeg.
have hRem := @sobolev_taylor_integral_majorant R Y NY hNY _ W 0 1
  (f (a+v)-S) w hR hI hW.
have hSum : NY S <= \sum_(i < k.+1) P i.
  rewrite /S.
  apply: (le_trans (real_seminorm_sum hNY.1 _)).
  by apply: ler_sum=> i _; apply: hP.
have hTri := real_seminorm_triangle hNY.1 S (f (a+v)-S).
rewrite addrC subrK in hTri.
exact: le_trans hTri (lerD hSum hRem).
Qed.
