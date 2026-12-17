(** Federer (1969), 4.3.16, p. 457. Fix a single closed source
    ball for the compact homotopy. The nearest point construction
    of 1.7.13, p. 37, extends each map from this ball with the
    same Lipschitz bound and preserves the uniform displacement. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanClosedBallRetraction MetricClosedBalls LipschitzUP LipschitzBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentClosedBallExtension.
Variable R : realType.
Variables n p : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation I i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation Ball M := [set x : T n | N n x <= M].
Local Notation Bound A f L := (@is_metric_lipschitz_bound R (T n) (T p) A f L).

(** Source for [current_tangent_closed_ball_extension]: use the
    same nearest-point map for both endpoints of the homotopy in
    Federer 4.3.16, p. 457. This is the ball case of the
    nonexpanding projection of 1.7.13, p. 37. *)
Lemma current_tangent_closed_ball_extension M : 0 <= M ->
  exists retract : X n -> X n,
    (forall x, Ball M (retract x)) /\
    (forall x, Ball M x -> retract x = x) /\
    (forall f : X n -> X p, forall L, Bound (Ball M) f L ->
      Bound (Full n) (fun x => f (retract x)) L).
Proof.
move=> hM.
have [retract [hBall [hFixed hLip]]] := @euclidean_closed_ball_retraction_exists R n 0 M hM.
have eBall x : @metric_closed_ball R [the metricType R of I n] (0 : I n) M x <-> Ball M x.
  change (is_true (mdist (0 : I n) x <= M) <-> is_true (N n x <= M)).
  by rewrite inner_metric_distanceE sub0r inner_normN.
exists retract; split=> [x|].
  exact: (eBall _).1 (hBall x).
split.
  by move=> x hx; exact: hFixed x ((eBall x).2 hx).
move=> f L hL; split; first exact: hL.1.
move=> x y _ _.
have h := hL.2 (retract x) (retract y) ((eBall _).1 (hBall x)) ((eBall _).1 (hBall y)).
have hDist : mdist (retract x : T n) (retract y : T n) <= mdist x y.
  rewrite !real_norm_metric_distanceE -!inner_metric_distanceE.
  by have h' := hLip.2 x y Logic.I Logic.I; rewrite mul1r in h'.
exact: le_trans h (ler_wpM2l hL.1 hDist).
Qed.
End CurrentTangentClosedBallExtension.
