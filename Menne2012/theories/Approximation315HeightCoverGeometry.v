(** Menne (2010), proof of Lemma 3.15(6), observations (i) and
    (ii), p. 397, and Menne (2012), proof of Lemma 5.7(8), p. 34.
    Apply the nearby-full-fibre property inside the fivefold
    enlarged ball. The transverse bound gives an ambient
    displacement of at most twelve times the selected radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import Approximation315HeightNear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCoverGeometry.
Variables (R : realType) (n m Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (n+m)).
Local Notation X := (inner_metric_space (IP (n+m))).
Local Notation Y0 := (inner_metric_space (IP n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation N := (inner_norm (IP (n+m))).
Variables (T : projection_grassmann R (n+m) n)
  (p : Hom E (R_n R n)) (q : Hom E (R_n R m)).
Local Notation P := (set_val T : Hom E E).
Local Notation pm := (p : X -> Y0).
Hypothesis projections : menne_3_14_projections T p q.
Variables (mu : set X -> \bar R) (H : set X) (F : set Y0) (fibre : Y0 -> set X).
Variables (a c y : Y0) (r t lambda L : R) (d : X -> R) (g : Y0 -> R).
Local Notation B := (metric_closed_ball c t).
Local Notation E5 := (metric_closed_ball c (5*t) `&` metric_closed_ball a r).
Local Notation X5 := (H `&` (pm @^-1` E5)).
Local Notation bound x z := (N ((z-x)-P (z-x)) <= L*N (P (z-x))).

Theorem menne_3_15_height_enlarged_ball :
  is_measure mu -> 0 <= L <= 1 -> 0 < t -> 6*t <= lambda*r -> (B `&` F) y ->
  (forall z, fibre y z -> p z = y) ->
  (forall x, H x -> mdist (p x : Y0) y <= lambda*r -> exists2 z, fibre y z & bound x z) ->
  (forall x z, X5 x -> fibre y z -> bound x z ->
    d x <= L*mdist (p x : Y0) (p z)+g y) ->
  (mu (\bigcup_(z in fibre y) metric_closed_ball z (12*t)) <=
      ((Q%:R+1)*omega*(12*t)^+n)%:E)%E ->
  (forall x, X5 x -> d x <= 6*L*t+g y) /\
  (mu X5 <= (((Q%:R+1)*(12:R)^+n)%:E) * Leb B)%E.
Proof.
move=> measure_mu /andP [L0 L1] t0 small y_in p_fibre nearby d_near mass.
have base_distance x : X5 x -> mdist (p x : Y0) y <= 6*t.
  move=> [_ [px_c _]].
  have first : mdist (p x : Y0) c <= 5*t by rewrite metric_sym; exact: px_c.
  have other : mdist c y <= t := y_in.1.
  have h := le_trans (metric_triangle (p x : Y0) c y) (lerD first other).
  lra.
have neighbour x : X5 x -> exists z, fibre y z /\ bound x z /\ mdist x z <= 12*t.
  move=> Xx.
  have close := base_distance x Xx.
  have [z z_fibre transverse] := @nearby x Xx.1 (le_trans close small).
  have [near _] := menne_3_15_height_near_geometry projections transverse.
  rewrite (p_fibre z z_fibre) in near.
  have scaled := ler_wpM2l (addr_ge0 ler01 L0) close.
  have scale_two : (1+L)* (6*t) <= 12*t.
    have h : 0 <= 6*t by rewrite mulr_ge0 ?ler0n ?ltW.
    have w := ler_wpM2r h (lerD (lexx 1) L1).
    lra.
  by exists z; split=> //; split=> //; exact: le_trans near (le_trans scaled scale_two).
split.
- move=> x Xx; have [z [z_fibre [transverse _]]] := neighbour x Xx.
  have h := @d_near x z Xx z_fibre transverse.
  rewrite (p_fibre z z_fibre) in h.
  have compare := ler_wpM2l L0 (base_distance x Xx).
  lra.
- have included : X5 `<=` \bigcup_(z in fibre y) metric_closed_ball z (12*t).
    move=> x Xx; have [z [z_fibre [_ x_near]]] := neighbour x Xx.
    exists z=> //; by change (is_true (mdist z x <= 12*t)); rewrite metric_sym.
  apply: le_trans (measure_mono measure_mu included) _.
  rewrite (euclidean_closed_ball_normalized_volume _ (ltW t0)) -EFinM.
  have -> : ((Q%:R+1)*(12:R)^+n)*(omega*t^+n) = (Q%:R+1)*omega*(12*t)^+n.
    by rewrite exprMn; ring.
  exact: mass.
Qed.

End HeightCoverGeometry.
