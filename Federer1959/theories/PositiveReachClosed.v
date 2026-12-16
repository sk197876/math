(** Federer (1959), 4.2, p. 433. A set of positive reach
    is closed. Used in the proof of MK2 Lemma 4.4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormInequalities InnerNearestUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma federer1959_4_2_positive_reach_closed (R : realType) n
    (A : set (inner_metric_space (@euclidean_inner_productP R n))) :
  (0 < federer1959_reach A)%E -> closed A.
Proof.
move=> hReach.
pose hP := @euclidean_inner_productP R n.
pose N := inner_norm hP.
pose E := inner_metric_space hP.
have [rho [hR hr]] : exists r : R, 0 < r /\ (r%:E < federer1959_reach A)%E.
  case: (federer1959_reach A) hReach=> [d| |] hd.
  - have hD : 0<d by move: hd; rewrite lte_fin.
    exists (d/2); split; first by rewrite divr_gt0 ?ltr0n.
    by rewrite lte_fin ltr_pdivrMr ?ltr0n // -{1}(mulr1 d) (ltr_pM2l hD) ltr1n.
  - exists 1; split; first exact: ltr01.
    exact: ltry.
  - by move: hd; rewrite ltNge leNye.
apply/(closure_id A); apply/seteqP; split; first exact: subset_closure.
move=> x hx.
have hNear eps (he : 0<eps) : exists y : E, A y /\ N (x-y)<eps.
  have hN : nbhs x [set y : E | mdist x y < eps].
    apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
    by exists eps.
  have [y [hy hxy]] := hx _ hN.
  by exists y.
have [a [ha hxa]] := hNear rho hR.
have hDist : (federer1959_distance A x < federer1959_reach A)%E.
  apply: le_lt_trans (federer1959_distance_upper x ha) _.
  exact: lt_trans (ltac:(by rewrite lte_fin) : ((N (x-a))%:E < rho%:E)%E) hr.
have [b [hB _]] := federer1959_reach_unique hDist.
have hxB : x=b.
  apply/eqP; apply: contraT=> hxb.
  have hpos : 0<N (x-b) by rewrite inner_norm_gt0 subr_eq0.
  have [c [hc hxc]] := hNear (N (x-b)) hpos.
  have h := le_lt_trans (inner_nearest_minimal_law hB hc) hxc.
  by rewrite ltxx in h.
by rewrite hxB; exact: inner_nearest_member_law hB.
Qed.
