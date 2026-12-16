(** Kolasiński, Lemma 9.22, equations (ip:on-Y) and (ip:lip).
    The extension on the twice-radius good base has a bounded
    representative agreeing on a neighbourhood of that base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm CoveringFamilyUP
  MetricClosedBalls LipschitzUP RealMetricBackground.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import DecayMatchingExtension DecayInterpolationBoundedRepresentative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingHeightData.
Variables (R : realType) (m l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (E : set (X m)) (f : X m -> MP) (g v : X m -> X l) (s Lambda : R).
Local Notation repeated y := (menne_repeated_point Q y).
Local Notation h x := (menne_matching_distance (f x) (repeated (v x))).
Local Notation root := (Num.sqrt (Q%:R : R)).

Theorem mk2_9_22_matching_height_data :
  (0 < Q)%N -> 0 < s -> Lambda <= (Q%:R)^-1 ->
  E `<=` @metric_closed_ball R (X m) 0 (2*s) ->
  is_metric_lipschitz_bound E f Lambda -> is_metric_lipschitz_bound E v Lambda ->
  exists (K : X m -> R) (M : R), 0 <= M /\ (forall x, `|K x| <= M) /\
    (forall x y, `|K x-K y| <= 2*N m (x-y)) /\
    (forall x, E x -> K x=h x) /\
    forall x, E x -> f x = repeated (g x) -> K x = root*N l (g x-v x).
Proof.
move=> Q0 s0 Lambda_Q inside lip_f lip_v.
have [H [agrees [lip_H [L2 coincident]]]] := @mk2_9_22_matching_height_extension R (X m) (X l) Q
  E f g v Lambda Q0 Lambda_Q lip_f lip_v.
have lips x y : `|H x-H y| <= 2*N m (x-y).
  have bound := lip_H.2 x y Logic.I Logic.I.
  rewrite real_line_metric_distanceE inner_metric_distanceE in bound.
  exact: le_trans bound (ler_wpM2r (inner_norm_nonnegative (IP m) _) L2).
have positive : 0 < 3*s by rewrite mulr_gt0 ?ltr0n.
have two0 : 0 <= (2:R) by rewrite ler0n.
have [K [equal [bounded K_lip]]] := @mk2_9_22_bounded_lipschitz_representative R m 0 (3*s) 2 H
  positive two0 (fun x y _ _ => lips x y).
have E_ball x : E x -> @metric_open_ball R (X m) 0 (3*s) x.
  move=> Ex; apply: le_lt_trans (inside x Ex) _.
  by rewrite ltr_pM2r ?s0 ?ltr_nat.
exists K, (`|H 0|+2*(3*s)); split.
  exact: addr_ge0 (normr_ge0 _) (mulr_ge0 two0 (ltW positive)).
split; first exact bounded.
split; first exact K_lip.
split.
- move=> x Ex; exact: etrans (equal x (E_ball x Ex)) (agrees x Ex).
move=> x Ex same.
by rewrite (equal x (E_ball x Ex)) (coincident x Ex same) inner_metric_distanceE.
Qed.

End DecayMatchingHeightData.
