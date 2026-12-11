(** Giusti (2003), section 10.2, equation (10.22). Compare
    the concentric half-cubes and Euclidean half-balls so the flat
    Sobolev estimates apply to the derivative fields of (10.21). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueHaar
  InnerNorm InnerNormedTopology InnerMetric EuclideanCoordinateMetric FiniteCoordinates.
From Giusti2003 Require Import BoundaryHalfCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeBallInclusions.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).

Lemma giusti_10_22_half_ball_in_half_cube r : U r `<=` Q r.
Proof.
move=> x [hx hPos] i.
have hN := le_lt_trans (@euclidean_coordinate_norm_bound R m i x) hx.
have /andP[hlo hhi] : (-r < x i < r) by rewrite -ltr_norml.
apply/andP; split=> //.
by case: (eqVneq i ord0)=> [->|hi]; rewrite ?eqxx ?(negbTE hi).
Qed.

Lemma giusti_10_22_small_half_cube_in_half_ball r :
  0 < r -> Q (r / (2 * m%:R)) `<=` U r.
Proof.
move=> hr x hx.
pose d := r / (2 * m%:R).
have hm0 : 0 < (m%:R : R) by rewrite ltr0n.
have hd0 : 0 < 2 * (m%:R : R) by rewrite mulr_gt0 ?ltr0n.
have hd : 0 < d := divr_gt0 hr hd0.
have hN := @euclidean_norm_coordinate_sum R m x.
rewrite inner_norm_topologyE in hN.
have hB i : `|x i| <= d.
  apply: ltW; rewrite ltr_norml.
  have /andP[hlo hhi] := hx i.
  apply/andP; split=> //.
  change (is_true ((if i == ord0 then (0:R) else -d) < x i)) in hlo.
  case e0 : (i == ord0) in hlo.
  - have hNeg : -d < (0:R) by rewrite oppr_lt0.
    exact: lt_trans hNeg hlo.
  exact: hlo.
have hSum : (\sum_(i : 'I_m) `|x i|) <= m%:R * d.
  have eS : (\sum_(i : 'I_m) d) = m%:R * d by rewrite sumr_const card_ord mulr_natl.
  by rewrite -eS; apply: ler_sum=> i _; exact: hB.
split.
- apply: le_lt_trans (le_trans hN hSum) _.
  rewrite /d mulrA (@ltr_pdivrMr R _ _ _ hd0).
  have e : r * (2 * m%:R) = 2 * (m%:R * r) by ring.
  rewrite e -{1}[m%:R * r]mul1r (ltr_pM2r (mulr_gt0 hm0 hr)).
  by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
by have /andP[] := hx ord0; rewrite eqxx.
Qed.
End BoundaryHalfCubeBallInclusions.
