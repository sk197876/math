(** Kolasiński, Lemma 9.22, eq:ip:on-Y and eq:ip:lip.
    Extend the comparison distance on the good base by Federer 2.10.44
    and keep the exact repeated-fibre identity on the coincidence set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import CoveringFamilyUP RealMetricBackground MetricPairDistance LipschitzUP LipschitzBasic LipschitzConstant
  McShaneExtensionTheorem.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingExtension.
Variables (R : realType) (X Y : metricType R) (Q : nat).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation QM := [the metricType R of M].
Variables (E : set X) (f : X -> M) (g v w : X -> Y) (Lambda : R).
Local Notation repeated y := (menne_repeated_point Q y).
Local Notation height v x := (menne_matching_distance (f x) (repeated (v x))).
Local Notation root := (Num.sqrt (Q%:R : R)).

Theorem mk2_9_22_matching_height_change x :
  `|height v x-height w x| <= root*mdist (v x) (w x).
Proof.
have h := @metric_pair_distance_change_bound R QM (f x) (repeated (v x)) (f x) (repeated (w x)).
change (is_true (`|height v x-height w x| <= menne_matching_distance (f x) (f x) +
  menne_matching_distance (repeated (v x)) (repeated (w x)))) in h.
by rewrite menne_matching_distancexx menne_matching_distance_repeated add0r in h.
Qed.

Theorem mk2_9_22_matching_height_extension :
  (0 < Q)%N -> Lambda <= (Q%:R)^-1 -> is_metric_lipschitz_bound E f Lambda ->
  is_metric_lipschitz_bound E v Lambda ->
  exists K : X -> R, (forall x, E x -> K x = height v x) /\
    is_metric_lipschitz_bound setT (K : X -> real_line_metric R) (Lambda*(1+root)) /\
    Lambda*(1+root) <= 2 /\
    forall x, E x -> f x = repeated (g x) -> K x = root*mdist (g x) (v x).
Proof.
move=> Q0 Lambda_Q lip_f lip_v.
have root0 : 0 <= root := sqrtr_ge0 _.
have L0 : 0 <= Lambda*(1+root) := mulr_ge0 lip_f.1 (addr_ge0 ler01 root0).
have lip_height : is_metric_lipschitz_bound E (fun x => (height v x : real_line_metric R)) (Lambda*(1+root)).
  split; first exact L0.
  move=> x y Ex Ey; rewrite real_line_metric_distanceE.
  have h := @metric_pair_distance_change_bound R QM (f x) (repeated (v x)) (f y) (repeated (v y)).
  change (is_true (`|height v x-height v y| <= menne_matching_distance (f x) (f y) +
    menne_matching_distance (repeated (v x)) (repeated (v y)))) in h.
  rewrite menne_matching_distance_repeated in h.
  apply: le_trans h _.
  have f_bound : menne_matching_distance (f x) (f y) <= Lambda*mdist x y := lip_f.2 x y Ex Ey.
  have v_bound := ler_wpM2l root0 (lip_v.2 x y Ex Ey).
  have regroup : Lambda*mdist x y+root*(Lambda*mdist x y) = (Lambda*(1+root))*mdist x y by ring.
  by rewrite -regroup; exact: lerD f_bound v_bound.
have lip := metric_lipschitz_of_bound lip_height.
have [K [global [agrees same]]] := @federer_2_10_44_scalar R X E (fun x => height v x) lip.
exists K; split; first exact agrees.
split.
- have optimal := least_metric_lipschitz_bound (metric_lipschitz_constant_specification global).
  rewrite same in optimal.
  have lower := metric_lipschitz_constant_minimal lip lip_height.
  split; first exact L0.
  by move=> x y _ _; exact: le_trans (optimal.2 x y I I) (ler_wpM2r (mdist_ge0 x y) lower).
split; last by move=> x Ex repeated_f; rewrite agrees // repeated_f menne_matching_distance_repeated.
have Q1 : (1:R) <= Q%:R by rewrite ler1n.
have q0 : (0:R) < Q%:R by rewrite ltr0n.
have root_le : root <= (Q%:R : R).
  rewrite -(@ler_pXn2r R 2%N isT _ _ root0 (ltW q0)) (sqr_sqrtr (ltW q0)) expr2.
  by have h := ler_wpM2l (ltW q0) Q1; rewrite mulr1 in h.
have bound := ler_wpM2r (addr_ge0 ler01 root0) Lambda_Q.
apply: le_trans bound _.
have sum_bound := lerD Q1 root_le.
have reciprocal : (0:R) <= (Q%:R)^-1 by rewrite invr_ge0 ltW.
have final := ler_wpM2l reciprocal sum_bound.
have two : (1+1:R) = 2 by ring.
by rewrite [((Q%:R)^-1)*(Q%:R+Q%:R)]mulrDr !mulVf ?gt_eqF // two in final.
Qed.

End DecayMatchingExtension.
