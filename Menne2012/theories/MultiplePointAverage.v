(** Menne (2012), 2.1, p. 11. The average of Q atoms is the
    integral of the identity against their mass divided by Q.
    The optimal matching and Cauchy–Schwarz give its Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MultiplePointAverage.
Variables (R : realType) (n Q : nat).
Local Notation hV := (@euclidean_inner_productP R n).
Local Notation V := [the metricType R of inner_metric_space hV].
Local Notation N := (inner_norm hV).
Local Notation Atoms := (Q.-tuple V).
Local Notation Points := (menne_qpoint V Q).

Definition menne_multiple_point_average (A : Points) : V :=
  (Q%:R)^-1 *: \sum_i tnth (menne_qpoint_atoms A) i.

Lemma menne_multiple_point_averageE (a : Atoms) :
  menne_multiple_point_average (menne_qpoint_of_tuple a)
  = (Q%:R)^-1 *: \sum_i tnth a i.
Proof.
have /menne_qpoint_of_tuple_perm [p hp] :=
  menne_qpoint_atomsK (menne_qpoint_of_tuple a).
rewrite /menne_multiple_point_average; congr (_ *: _).
rewrite [RHS](reindex_inj (@perm_inj _ p)).
by apply: eq_bigr=> i _; rewrite hp.
Qed.

Local Lemma multiple_point_norm_sum (a : 'I_Q -> V) :
  N (\sum_i a i) <= \sum_i N (a i).
Proof.
elim/big_ind2: _ => [|b x c y hx hy|i _].
- by rewrite inner_norm0.
- exact: le_trans (inner_norm_triangle hV x y) (lerD hx hy).
- exact: lexx.
Qed.

Local Lemma multiple_point_scalar_sum (d : 'I_Q -> R) :
  \sum_i d i <= Num.sqrt (Q%:R : R) * Num.sqrt (\sum_i (d i)^+2).
Proof.
pose hB := @euclidean_inner_productP R Q.
pose one : R_n R Q := [ffun _ => 1].
pose v : R_n R Q := [ffun i => d i].
have norm_one : inner_norm hB one = Num.sqrt (Q%:R : R).
  apply: inner_norm_value; first exact: sqrtr_ge0.
  rewrite sqr_sqrtr ?ler0n // /euclidean_inner_product.
  under eq_bigr do rewrite /one ffunE mul1r.
  by rewrite sumr_const card_ord.
have norm_v : inner_norm hB v = Num.sqrt (\sum_i (d i)^+2).
  apply: inner_norm_value; first exact: sqrtr_ge0.
  rewrite sqr_sqrtr; first by apply: eq_bigr=> i _; rewrite /v ffunE expr2.
  by apply: sumr_ge0=> i _; exact: sqr_ge0.
have pairing : euclidean_inner_product one v = \sum_i d i.
  by apply: eq_bigr=> i _; rewrite /one /v !ffunE mul1r.
by have := inner_cauchy_upper hB one v; rewrite norm_one norm_v pairing.
Qed.

Theorem menne_multiple_point_average_lipschitz :
  (0 < Q)%N -> forall A B : Points,
  N (menne_multiple_point_average A - menne_multiple_point_average B)
    <= (Num.sqrt (Q%:R : R))^-1 * menne_matching_distance A B.
Proof.
move=> Qpos A B.
have [a <-] := menne_qpoint_tuple_exists A.
have [b <-] := menne_qpoint_tuple_exists B.
pose p := menne_optimal_matching a b.
rewrite !menne_multiple_point_averageE menne_matching_distanceE.
rewrite [\sum_i tnth b i](reindex_inj (@perm_inj _ p)).
rewrite -scalerBr -sumrB inner_normZ ger0_norm ?invr_ge0 ?ler0n //.
have qpos : 0 < (Q%:R : R) by rewrite ltr0n.
have sqpos : 0 < Num.sqrt (Q%:R : R) by rewrite sqrtr_gt0.
have e : (Q%:R : R)^-1 * Num.sqrt (Q%:R : R)
    = (Num.sqrt (Q%:R : R))^-1.
  apply: (mulIf (lt0r_neq0 sqpos)).
  by rewrite -mulrA -expr2 sqr_sqrtr ?ltW // !mulVf ?lt0r_neq0.
rewrite -e -mulrA; apply: ler_wpM2l; first by rewrite invr_ge0 ler0n.
apply: le_trans (multiple_point_norm_sum _) _.
exact: multiple_point_scalar_sum.
Qed.

Lemma menne_multiple_point_average_repeated (x : V) :
  (0 < Q)%N ->
  menne_multiple_point_average (menne_repeated_point Q x) = x.
Proof.
move=> Qpos.
have qpos : 0 < (Q%:R : R) by rewrite ltr0n.
rewrite /menne_repeated_point menne_multiple_point_averageE.
under eq_bigr do rewrite tnth_mktuple.
by rewrite sumr_const card_ord -scaler_nat scalerA mulVf ?gt_eqF // scale1r.
Qed.

Theorem menne_multiple_point_average_sharp (x y : V) C :
  (0 < Q)%N -> x != y ->
  (forall A B : Points,
    N (menne_multiple_point_average A - menne_multiple_point_average B)
    <= C * menne_matching_distance A B) ->
  (Num.sqrt (Q%:R : R))^-1 <= C.
Proof.
move=> Qpos distinct bound.
have hd : 0 < mdist x y by rewrite mdist_gt0.
have qpos : 0 < (Q%:R : R) by rewrite ltr0n.
have sqpos : 0 < Num.sqrt (Q%:R : R) by rewrite sqrtr_gt0.
have estimate := bound (menne_repeated_point Q x) (menne_repeated_point Q y).
rewrite !menne_multiple_point_average_repeated //
  menne_matching_distance_repeated
  -inner_metric_distanceE mulrA in estimate.
have estimate' : 1 * mdist x y <= (C * Num.sqrt (Q%:R : R)) * mdist x y.
  by rewrite mul1r.
rewrite (ler_pM2r hd) in estimate'.
have wanted : 1 / Num.sqrt (Q%:R : R) <= C.
  by rewrite ler_pdivrMr.
by move: wanted; rewrite mul1r.
Qed.

End MultiplePointAverage.
