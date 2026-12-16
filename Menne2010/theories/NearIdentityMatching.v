(** Menne (2010), 2.2, p. 374. Near the base point of
    an affine Q-valued map, each sheet is closer to its
    own base value than to any different base value.
    The identity matching then gives the metric slope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals perm topology lra.
From Federer Require Import FinitePositiveRadiusCutoff GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomOperator FiniteCoordinates InnerMetric InnerNorm Hom HomSpaceTopology.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearIdentityMatching.
Variables (R : realType) (V : metricType R) (Q : nat).
Variables a b : Q.-tuple V.

Theorem menne_matching_near_identity d :
  (forall i, mdist (tnth b i) (tnth a i) < d) ->
  (forall i j, tnth a i != tnth a j -> 2*d <= mdist (tnth a i) (tnth a j)) ->
  menne_tuple_distance b a = Num.sqrt (\sum_i (mdist (tnth b i) (tnth a i))^+2).
Proof.
move=> nearby separated.
have nearest i j : mdist (tnth b i) (tnth a i) <= mdist (tnth b i) (tnth a j).
  case: (eqVneq (tnth a i) (tnth a j))=> [->|distinct]; first exact: lexx.
  have tri := metric_triangle (tnth a i) (tnth b i) (tnth a j).
  rewrite (metric_sym (tnth a i) (tnth b i)) in tri.
  have hi := nearby i.
  have hij := separated i j distinct.
  lra.
have identityE :
    menne_matching_length b a (1%g) = Num.sqrt (\sum_i (mdist (tnth b i) (tnth a i))^+2).
  by rewrite /menne_matching_length; congr Num.sqrt; apply: eq_bigr=> i _; rewrite perm1.
rewrite -identityE; apply/eqP; rewrite eq_le menne_tuple_distance_le /=.
rewrite /menne_tuple_distance /menne_matching_length.
apply: ler_wsqrtr; apply: ler_sum=> i _.
rewrite perm1; apply: lerXn2r.
- exact: mdist_ge0.
- exact: mdist_ge0.
- exact: nearest.
Qed.

End NearIdentityMatching.

Section AffineMatching.
Variables (R : realType) (n m Q : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation C := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space C).
Local Notation EX := (R_n R n).
Local Notation EY := (R_n R m).
Local Notation N := (inner_norm P).
Local Notation op := (@euclidean_operator_norm R n m).
Variables (values : 'I_Q -> EY) (linear : 'I_Q -> Hom EX EY).
Local Notation f := (menne_affine_multiple_point values linear).

Theorem menne_affine_matching_near_base :
  exists r, 0 < r /\ forall v : EX, N v < r ->
    menne_matching_distance (f v) (f 0) = Num.sqrt (\sum_i (inner_norm C (linear i v))^+2).
Proof.
pose a := [tuple (values i : Y) | i < Q].
pose b v := [tuple (values i + linear i v : Y) | i < Q].
pose separated (ij : ('I_Q * 'I_Q)%type) t :=
  values ij.1 != values ij.2 -> 2*t <= mdist (values ij.1 : Y) (values ij.2 : Y).
have pair_radius ij : exists r : R, 0 < r /\ forall t, 0 < t < r -> separated ij t.
  case: (eqVneq (values ij.1) (values ij.2))=> [same|different].
  - exists 1; split; first exact: ltr01.
    by move=> t _; rewrite /separated same eqxx.
  - pose d := mdist (values ij.1 : Y) (values ij.2 : Y).
    have dp : 0 < d by rewrite /d mdist_gt0.
    exists (d/2); split; first by rewrite divr_gt0.
    by move=> t /andP [_ ht] _; change (2*t <= d); lra.
have [h [positive_h all_pairs]] := finite_common_positive_radius_bound pair_radius.
pose d := h/2.
have positive_d : 0 < d by rewrite /d divr_gt0.
have d_small : 0 < d < h by apply/andP; split=> //; rewrite /d; lra.
pose M := 1 + \sum_i op (linear i).
have op_pos i : 0 <= op (linear i) by exact: hom_operator_norm_nonnegative.
have positive_M : 0 < M.
  by rewrite /M ltr_wpDr ?ltr01 //; exact: sumr_ge0 (fun i _ => op_pos i).
have op_le i : op (linear i) <= M.
  have rest : 0 <= \sum_(j | j != i) op (linear j) by apply: sumr_ge0=> j _; exact: op_pos.
  rewrite /M (bigD1 i) //=; lra.
exists (d/M); split; first by rewrite divr_gt0.
move=> v hv.
have scaled_v : M * N v < d.
  by move: hv; rewrite ltr_pdivlMr // mulrC.
have distanceE i : mdist (tnth (b v) i) (tnth a i) = inner_norm C (linear i v).
  by rewrite /a /b !tnth_mktuple inner_metric_distanceE addrAC subrr add0r.
have zeroE : f 0 = menne_qpoint_of_tuple a.
  rewrite /menne_affine_multiple_point; congr menne_qpoint_of_tuple.
  apply: eq_from_tnth=> i; rewrite /a !tnth_mktuple.
  by change (values i + hom_as_linear (linear i) 0 = values i); rewrite linear0 addr0.
rewrite zeroE /menne_affine_multiple_point menne_matching_distanceE.
have hmatch := @menne_matching_near_identity R Y Q a (b v) d.
rewrite hmatch; last first.
- move=> i j; rewrite /a !tnth_mktuple.
  exact: (all_pairs d d_small (i,j)).
- move=> i; rewrite distanceE.
  have linear_bound := @hom_operator_norm_bound R EX EY _ _ P C n _ (@coordinate_basisP R n) (linear i) v.
  exact: le_lt_trans (le_trans linear_bound (ler_wpM2r (inner_norm_nonnegative P v) (op_le i))) scaled_v.
congr Num.sqrt; by apply: eq_bigr=> i _; rewrite distanceE.
Qed.

End AffineMatching.
