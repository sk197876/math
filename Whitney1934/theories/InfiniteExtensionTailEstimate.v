(** Whitney (1934), §12, (12.6), pp. 72–73. Each
    differentiated Taylor tail contributes one uncancelled
    factor of the distance used to choose its truncation order. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNearestUP FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionBallCoverUP
  WhitneyOverlapGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TailGeometry.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variable A : set X.
Hypotheses (closed_A : closed A) (nonempty_A : A !=set0).
Variable xi : X -> X.
Hypothesis nearest : forall x, is_inner_nearest IP x A (xi x).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation h := (federer_cover_radius Phi).
Variable S : set X.
Hypothesis cover : is_federer_partition_ball_cover Phi S.
Local Notation overlap x := (lipschitz_radius_overlap S h 10 10 x).
Local Notation dist x := (N (x-xi x)).

Lemma whitney_12_tail_overlap_geometry a x s :
  A a -> U x -> N (x-a) <= 1/4 -> overlap x s ->
  [ /\ 0 < dist s, dist s <= 60*h x, dist s <= 3*dist x & N (x-xi s) <= 15*dist s ].
Proof.
move=> Aa Ux close active.
have [dx0 [_ [rx _]]] := @whitney_nearest_geometry R m A nonempty_A xi nearest a x Aa Ux close.
have [rs [xs _]] := @whitney_overlap_geometry R m A closed_A nonempty_A xi nearest S cover a x s Aa Ux close active.
have ratio := @whitney_overlap_radius R m A closed_A S cover x s Ux active.
have ds0 := @whitney_nearest_positive R m A xi nearest s
  (@whitney_center_in_domain R m A S cover s active.1).
have hs0 : 0 < h s by lra.
have upper := (andP (partition_ball_radius_ratios cover Ux active)).2.
rewrite ler_pdivrMr // in upper.
have triangle := @whitney_three_point_inequality R m x (xi s) s.
have same : N (x-s) = N (s-x) by rewrite -opprB inner_normN.
rewrite same in triangle.
split=> //; lra.
Qed.

End TailGeometry.

Lemma whitney_12_tail_leibniz_weight (R : realType) (p i j : nat) (d t h V C : R) :
  (j <= i <= p)%N -> 0 < t -> t <= 60*h -> t <= 3*d -> 0 <= V -> 0 <= C ->
  (V/h^+(i-j))*(C*(15*t)^+(p.+1-j)) <=
    V*60^+(i-j)*15^+(p.+1-j)*3^+(p-i)*(C*t)*d^+(p-i).
Proof.
move=> /andP[ji ip] t0 th td V0 C0.
have d0 : 0 <= d by lra.
have h0 : 0 < h by lra.
have reciprocal : h^-1 <= 60/t.
  have commute : h^-1*t = t/h by rewrite mulrC.
  by rewrite ler_pdivlMr // commute ler_pdivrMr.
pose l := (i-j)%N.
pose k := (p-i)%N.
have power_reciprocal : (h^-1)^+l <= (60/t)^+l.
  have inv0 : 0 <= h^-1 by rewrite invr_ge0 ltW.
  by apply: lerXn2r; rewrite ?nnegrE //; exact: le_trans inv0 reciprocal.
have p_split : (p.+1-j = l+k.+1)%N.
  by rewrite /l /k addnS (subSn (leq_trans ji ip)) [(i-j+_)%N]addnC addnBA // subnK.
have balance : (60/t)^+l*t^+(p.+1-j) = 60^+l*t*t^+k.
  rewrite p_split !exprMn exprD exprS.
  have factor : (t^-1)^+l*t^+l = 1 by rewrite -exprMn mulVf ?gt_eqF // expr1n.
  transitivity (60^+l*t*t^+k*((t^-1)^+l*t^+l)); first ring.
  by rewrite factor mulr1.
have major : V/h^+l*(C*(15*t)^+(p.+1-j)) <= V*(60/t)^+l*(C*(15*t)^+(p.+1-j)).
  rewrite -exprVn.
  apply: (@ler_wpM2r R _ (mulr_ge0 C0 (exprn_ge0 _ (mulr_ge0 (ler0n R 15) (ltW t0))))).
  exact (@ler_wpM2l R V V0 _ _ power_reciprocal).
apply: le_trans major _.
rewrite [(15*t)^+(p.+1-j)]exprMn.
have reorder : V*(60/t)^+l*(C*(15^+(p.+1-j)*t^+(p.+1-j))) =
  V*15^+(p.+1-j)*C*((60/t)^+l*t^+(p.+1-j)) by ring.
rewrite reorder balance.
have p_bound : t^+k <= 3^+k*d^+k.
  have t_nonnegative := ltW t0.
  have product_nonnegative := le_trans t_nonnegative td.
  by rewrite -[(3:R)^+k*d^+k]exprMn; apply: lerXn2r; rewrite ?nnegrE.
have scale0 : 0 <= V*15^+(p.+1-j)*C*(60^+l*t).
  exact: mulr_ge0 (mulr_ge0 (mulr_ge0 V0 (exprn_ge0 _ (ler0n R _))) C0)
    (mulr_ge0 (exprn_ge0 _ (ler0n R _)) (ltW t0)).
rewrite [V*15^+(p.+1-j)*C*(60^+l*t*t^+k)]mulrA.
apply: le_trans (@ler_wpM2l R _ scale0 _ _ p_bound) _.
suff -> : V*60^+l*15^+(p.+1-j)*3^+k*(C*t)*d^+k =
  V*15^+(p.+1-j)*C*(60^+l*t)*(3^+k*d^+k) by exact: lexx.
ring.
Qed.
