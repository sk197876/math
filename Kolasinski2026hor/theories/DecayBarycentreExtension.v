(** Kolasiński, 9.10 and Remark 9.11. Apply the Lipschitz bound for
    the multiple-point mean to the approximation and extend it by
    Federer 2.10.43. The prescribed fibre at zero fixes the extension
    at zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  LipschitzUP LipschitzConstant KirszbraunExtensionUP KirszbraunExtensionConstruction.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage Approximation315Function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreExtension.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (A : set (X k)) (f : X k -> MP) (Lambda : R).

Theorem mk2_9_11_barycentre_extension_exact :
  (0 < Q)%N -> A (0 : X k) -> f 0 = menne_repeated_point Q (0 : X l) ->
  is_metric_lipschitz_bound A f Lambda ->
  exists g : X k -> X l, g 0 = 0 /\
    (forall x, A x -> g x = menne_multiple_point_average (f x)) /\
    is_metric_lipschitz_bound setT g ((Num.sqrt (Q%:R : R))^-1*Lambda) /\
    (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) /\
    forall b, is_metric_lipschitz_bound A (fun x => menne_multiple_point_average (f x)) b ->
      is_metric_lipschitz_bound setT g b.
Proof.
move=> Q0 at_origin origin [Lambda0 lip_f].
pose a x : X l := menne_multiple_point_average (f x).
pose c := (Num.sqrt (Q%:R : R))^-1.
have c0 : 0 <= c by rewrite /c invr_ge0 sqrtr_ge0.
have lip_a : is_metric_lipschitz_bound A a (c*Lambda).
  split; first exact: mulr_ge0 c0 Lambda0.
  move=> x y Ax Ay; rewrite inner_metric_distanceE.
  apply: le_trans (@menne_multiple_point_average_lipschitz R l Q Q0 (f x) (f y)) _.
  rewrite -mulrA; exact: (@ler_wpM2l R c c0 _ _ (lip_f x y Ax Ay)).
have [b [least_b b_bound]] := @menne_least_lipschitz_of_bound R (X k) (X l) A a
  (c*Lambda) lip_a.1 lip_a.2.
have [g extension] := kirszbraun_extension_exists (least_metric_lipschitz_bound least_b).
have agrees := kirszbraun_extension_agreement_law extension.
have smallest := kirszbraun_extension_bound_law extension.
have preserves b' : is_metric_lipschitz_bound A a b' -> is_metric_lipschitz_bound setT g b'.
  move=> bound_a; split; first exact: bound_a.1.
  move=> x y _ _; apply: le_trans (smallest.2 x y I I) _.
  exact: (@ler_wpM2r R _ (mdist_ge0 x y) _ _ (least_metric_lipschitz_minimal least_b bound_a)).
have bound := preserves (c*Lambda) lip_a.
exists g; split.
- by rewrite (agrees 0 at_origin) /a origin menne_multiple_point_average_repeated.
split; first exact: agrees.
split; first exact: bound.
split; last exact: preserves.
have root_Q : 1 <= Num.sqrt (Q%:R : R).
  have one_Q : (1:R) <= Q%:R by rewrite ler1n.
  by have := ler_wsqrtr one_Q; rewrite sqrtr1.
have c1 : c <= 1 by rewrite /c invf_le1 // (lt_le_trans ltr01 root_Q).
move=> x y.
have smaller := bound.2 x y I I.
rewrite !inner_metric_distanceE in smaller.
apply: le_trans smaller _.
apply: (@ler_wpM2r R _ (inner_norm_nonnegative (IP k) _)).
by rewrite -[leRHS]mul1r; exact: (@ler_wpM2r R Lambda Lambda0 _ _ c1).
Qed.

Theorem mk2_9_11_barycentre_extension :
  (0 < Q)%N -> A (0 : X k) -> f 0 = menne_repeated_point Q (0 : X l) ->
  is_metric_lipschitz_bound A f Lambda ->
  exists g : X k -> X l, g 0 = 0 /\
    (forall x, A x -> g x = menne_multiple_point_average (f x)) /\
    is_metric_lipschitz_bound setT g ((Num.sqrt (Q%:R : R))^-1*Lambda) /\
    forall x y, N l (g x-g y) <= Lambda*N k (x-y).
Proof.
move=> Q0 at_origin origin lip.
have [g [zero [agrees [sharp [bound _]]]]] :=
  mk2_9_11_barycentre_extension_exact Q0 at_origin origin lip.
by exists g.
Qed.

End DecayBarycentreExtension.
