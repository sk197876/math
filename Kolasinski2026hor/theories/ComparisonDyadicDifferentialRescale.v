(** Kolasiński, Lemma 10.16(a). Undo the dilation in the
    integral alternative. The order-j differential of the
    rescaled difference has the factor s^j/s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearNorm
  NormDifferentialUP NormHigherDifferentialUP NormHigherDifferentialUnique NormClassHigherUP
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormAffineDomainDifferentials.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicDifferentialRescale.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (Z : nat -> lmodType R) (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y) (ZN : forall i, Z i -> R).
Arguments ZN i _ : clear implicits.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variables (A B : set X) (s : R) (u v : X -> Y) (j : nat) (Du Dv Dw : X -> Z j).
Local Notation HD W f x d := (has_norm_higher_differential NX ev ZN W f j x d).
Local Notation w x := (s^-1 *: (v (s*:x)-u (s*:x))).

Theorem mk2_10_16_dyadic_differential_rescale :
  0 < s ->
  (forall x, A x -> norm_domain_interior NX A x) ->
  (forall x, B x -> norm_domain_interior NX B x) ->
  (forall x, B x -> A (s*:x)) ->
  (forall x, A x -> HD A u x (Du x)) ->
  (forall x, A x -> HD A v x (Dv x)) ->
  (forall x, B x -> HD B (fun y => w y) x (Dw x)) ->
  forall x, B x -> s^+j * ZN j (Dv (s*:x)-Du (s*:x)) = s * ZN j (Dw x).
Proof.
move=> s0 interior_A interior_B scaled_in u_diff v_diff w_diff x Bx.
have neg_u := @norm_higher_differential_field_scale R X Y NX NY hNX hNY Z ev ZN hZ A j u Du (-1) u_diff.
have subtract := @norm_higher_differential_field_add R X Y NX NY hNX hNY Z ev ZN hZ A j
  v (fun y => (-1:R)*:u y) Dv (fun y => (-1:R)*:Du y) v_diff neg_u.
have difference y : A y -> HD A (fun z => v z-u z) y (Dv y-Du y).
  move=> Ay.
  have f_eq : (fun z => v z+(-1:R)*:u z) = (fun z => v z-u z).
    by apply: funext=> z; rewrite scaleN1r.
  by have h := subtract y Ay; rewrite f_eq scaleN1r in h.
have rescale := @norm_higher_differential_affine_precomposition R X Y NX NY hNX hNY Z ev ZN hZ A interior_A
  (fun y => v y-u y) s 0 j (fun y => Dv y-Du y) difference.
pose B' := (fun y => A (s*:y+0)).
have B_B' y : B y -> B' y by rewrite /B' addr0; exact: scaled_in.
have restricted y : B y ->
    HD B (fun z => v (s*:z+0)-u (s*:z+0)) y (s^+j *: (Dv (s*:y+0)-Du (s*:y+0))).
  move=> By.
  apply: (@norm_higher_differential_open_restriction R X Y NX NY hNX hNY Z ev ZN hZ j B' B _
    B_B' interior_B y By _).1.
  exact: rescale (B_B' y By).
have scaled := @norm_higher_differential_field_scale R X Y NX NY hNX hNY Z ev ZN hZ B j
  (fun z => v (s*:z+0)-u (s*:z+0)) (fun y => s^+j *: (Dv (s*:y+0)-Du (s*:y+0)))
  s^-1 restricted x Bx.
have f_eq : (fun y => s^-1 *: (v (s*:y+0)-u (s*:y+0))) = (fun y => w y).
  by apply: funext=> y; rewrite addr0.
rewrite f_eq !addr0 scalerA in scaled.
have equal := @norm_higher_differential_unique R X Y NX NY hNX hNY Z ev ZN hZ B
  (fun y => w y) j x _ _ (w_diff x Bx) scaled.
have factor0 : 0 <= s^-1*s^+j by rewrite mulr_ge0 ?invr_ge0 ?exprn_ge0 ?ltW.
rewrite equal (real_seminorm_scale (continuous_multilinear_norm_is_norm hNY (hZ j)).1) (ger0_norm factor0).
by rewrite !mulrA mulfV ?gt_eqF // mul1r.
Qed.

End ComparisonDyadicDifferentialRescale.
