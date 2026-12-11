(** Federer (1969), 5.2.5, p. 539. Shrinking the
    ball makes every derivative square norm finite.
    On its compact closure the actual Hilbert field
    has a common bound. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets
  constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness NormMetric NormRegularity EuclideanNormClosedBalls
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  EllipticCompactL2Norm EllipticJetFields EllipticJetBallNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_jet_ball_finite_inside]: the
    opening reduction of the proof of Federer 5.2.5,
    p. 539. Every smaller ball whose closure is contained
    in the original domain has finite local jet norm. *)
Theorem elliptic_jet_ball_finite_inside (R : realType) m k
    (U : set (R_n R m)) (f : R_n R m -> R_n R k)
    (b : inner_metric_space (@euclidean_inner_productP R m)) (r : R) q :
  norm_class_all_orders (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R k)) U f ->
  metric_closed_ball b r `<=` [set x : inner_metric_space (@euclidean_inner_productP R m) | U x] ->
  exists a : R, @elliptic_jet_ball_l2_norm R m k U f q b r = a%:E.
Proof.
move=> hf hKU.
pose X := R_n R m.
pose Y := R_n R k.
pose hX := @euclidean_inner_productP R m.
pose hY := @euclidean_inner_productP R k.
pose GX := inner_norm_real_norm hX.
pose GY := inner_norm_real_norm hY.
pose NX := inner_norm hX.
pose NY := inner_norm hY.
pose T := inner_metric_space hX.
pose NT := real_norm_metric_space GX.
pose Z := @ContinuousMultilinear.space R q X Y NX NY GX GY.
pose B := metric_open_ball b r.
pose K := @metric_closed_ball R NT b r.
have hK : @compact NT K := @euclidean_norm_closed_ball_compact R m b r.
have hEq : K = metric_closed_ball b r.
  rewrite /K euclidean_norm_closed_ballE.
  apply/seteqP; split=> x; by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have hB : B `<=` K by move=> x hx; rewrite hEq; exact: ltW hx.
have hQU : K `<=` U by rewrite hEq.
have hBU : B `<=` U := subset_trans hB hQU.
have [C [hC [hLen hClass]]] := @elliptic_jet_hilbert_regular R m k U f q hf.
have hCont := norm_class_continuous (hClass 0%N).1.
have [a ha] := @elliptic_continuous_field_compact_l2_finite R m Z C hC U K B
  (@elliptic_jet R m k U f q) hK hQU hB hCont.
exists a.
rewrite (@elliptic_jet_ball_hilbert_normE R m k U f hf q b r C hC hBU hLen hCont).
exact: ha.
Qed.
