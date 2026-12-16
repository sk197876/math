(** Menne (2010), 2.2, p. 374.
    The identity matching bounds all difference quotients.
    Near each base point it gives equality, and homogeneity
    brings each direction into the neighbourhood of equality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals perm topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities Hom.
From Menne2010 Require Import MultiplePoints MatchingMetric
  AffineMultiplePoints NearIdentityMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AffineMatchingSlope.
Variables (R : realType) (n m Q : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation C := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space C).
Local Notation EX := (R_n R n).
Local Notation EY := (R_n R m).
Variables (values : 'I_Q -> EY) (linear : 'I_Q -> Hom EX EY).
Local Notation f := (menne_affine_multiple_point values linear).

Definition menne_affine_direction_length (v : EX) : R :=
  Num.sqrt (\sum_i (inner_norm C (linear i v))^+2).

Lemma menne_affine_direction_length_scale (c : R) (v : EX) :
  menne_affine_direction_length (c *: v) =
    `|c| * menne_affine_direction_length v.
Proof.
have sum_pos : 0 <= \sum_i (inner_norm C (linear i v))^+2.
  by apply: sumr_ge0=> i _; exact: sqr_ge0.
have sum_scale :
    \sum_i (inner_norm C (linear i (c *: v)))^+2 =
    `|c|^+2 * \sum_i (inner_norm C (linear i v))^+2.
  rewrite big_distrr; apply: eq_bigr=> i _.
  change ((inner_norm C (hom_as_linear (linear i) (c *: v)))^+2 =
    `|c|^+2 * (inner_norm C (linear i v))^+2).
  by rewrite linearZ /= inner_normZ exprMn.
by rewrite /menne_affine_direction_length sum_scale sqrtrM ?sqr_ge0 //
  sqrtr_sqr ger0_norm ?normr_ge0.
Qed.

Lemma menne_affine_matching_upper (x y : EX) :
  menne_matching_distance (f x) (f y) <= menne_affine_direction_length (x-y).
Proof.
rewrite /menne_affine_multiple_point menne_matching_distanceE.
apply: le_trans (menne_tuple_distance_le _ _ (1%g)) _.
suffices -> : menne_matching_length
    [tuple (values i + linear i x : Y) | i < Q]
    [tuple (values i + linear i y : Y) | i < Q] (1%g) =
    menne_affine_direction_length (x-y) by exact: lexx.
rewrite /menne_matching_length /menne_affine_direction_length.
congr Num.sqrt; apply: eq_bigr=> i _.
rewrite perm1 !tnth_mktuple inner_metric_distanceE.
congr (_ ^+ 2); congr (inner_norm C _).
have h := linearB (hom_as_linear (linear i)) x y.
rewrite h /=; apply: (addIr (values i + linear i y)).
by rewrite subrK addrCA subrK.
Qed.

Lemma menne_affine_matching_near (a : EX) :
  exists r, 0 < r /\ forall v : EX, inner_norm P v < r ->
    menne_matching_distance (f (a+v)) (f a) = menne_affine_direction_length v.
Proof.
pose shifted i := values i + linear i a.
have rebase v : f (a+v) = menne_affine_multiple_point shifted linear v.
  rewrite /menne_affine_multiple_point; congr menne_qpoint_of_tuple.
  apply: eq_from_tnth=> i; rewrite !tnth_mktuple /shifted.
  change (values i + hom_as_linear (linear i) (a+v) =
    values i + linear i a + linear i v).
  by rewrite linearD /= addrA.
have [r [positive_r equality]] := menne_affine_matching_near_base shifted linear.
exists r; split; first exact: positive_r.
move=> v small.
have at_base := rebase 0.
rewrite addr0 in at_base.
by rewrite (rebase v) at_base (equality v small).
Qed.

Lemma menne_affine_direction_bound_at (a : EX) (L : R) :
  (exists r, 0 < r /\ forall v : EX, inner_norm P v < r ->
    menne_matching_distance (f (a+v)) (f a) <= L * inner_norm P v) ->
  forall v : EX, menne_affine_direction_length v <= L * inner_norm P v.
Proof.
move=> [r [positive_r local]] v.
have [s [positive_s matching]] := menne_affine_matching_near a.
pose c := Num.min r s / (2 * (1 + inner_norm P v)).
have positive_v := inner_norm_nonnegative P v.
have positive_d : 0 < 2 * (1 + inner_norm P v).
  by apply: mulr_gt0; [exact: ltr0n | exact: ltr_wpDr positive_v ltr01].
have positive_c : 0 < c by rewrite /c divr_gt0 // lt_min positive_r positive_s.
have small : inner_norm P (c *: v) < Num.min r s.
  rewrite inner_normZ (ger0_norm (ltW positive_c)).
  have h : c * (2 * (1 + inner_norm P v)) = Num.min r s.
    by rewrite /c divfK // (gt_eqF positive_d).
  rewrite -h ltr_pM2l //.
  rewrite mulrDr mulr1; lra.
have /andP [small_r small_s] : (inner_norm P (c *: v) < r) &&
    (inner_norm P (c *: v) < s) by rewrite -lt_min.
have h := local (c *: v) small_r.
by rewrite (matching _ small_s) menne_affine_direction_length_scale inner_normZ
  (ger0_norm (ltW positive_c)) [L * (c * _)]mulrCA (ler_pM2l positive_c) in h.
Qed.

Theorem menne_affine_lipschitz_bound_at (a : EX) (L : R) :
  0 <= L ->
  (exists r, 0 < r /\ forall v : EX, inner_norm P v < r ->
    menne_matching_distance (f (a+v)) (f a) <= L * inner_norm P v) <->
  (forall x y : EX, menne_matching_distance (f x) (f y) <= L * inner_norm P (x-y)).
Proof.
move=> nonnegative_L; split; last first.
- move=> global; exists 1; split; first exact: ltr01.
  by move=> v _; have h := global (a+v) a; rewrite addrAC subrr add0r in h.
move=> local x y.
exact: le_trans (menne_affine_matching_upper x y) (menne_affine_direction_bound_at local (x-y)).
Qed.

End AffineMatchingSlope.
