(** MK2, Lemma 7.6. Scale the supported-gradient Morrey bound
    and add the half-ball mean gradient on the closed quarter ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates EuclideanCoordinateMetric RealPower HoStatement.
From MK2 Require Import AreaApproximationNormEstimate AreaHessianRadiusScaling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuarterBallEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation C s := [set x : T | NX x <= s].
Local Notation P := (@real_power R).

Theorem mk2_7_6_quarter_ball_estimate (r A B E : R)
    (F V : X -> H) (b : H) :
  (0 < m)%N -> 0 < r -> 0 <= A -> 0 <= E ->
  NH b <= B*P r (-(m%:R/2))*E ->
  (forall z, NX z = r/2 -> V z=0) ->
  (forall x, C (r/4) x -> V x=F x-b) ->
  (forall x y, C (r/2) x -> C (r/2) y ->
    NH (V x-V y) <= A*P r (-1/2-m%:R/2)*E*P (NX (x-y)) (1/2)) ->
  forall (N : H -> R) (hN : is_real_norm N),
    (forall L, N L <= NH L) ->
    (@ho_scaled_norm R T (real_norm_metric_space hN) N F (C ((r/4)%R)) r (1/2) <=
      (((B+2*A)*P r (-(m%:R/2))*E)%R)%:E)%E.
Proof.
move=> hm0 hr hA hE hb hZ hOn hOsc N hN hComp.
pose i := Ordinal hm0.
pose z : T := (r/2)*:coordinate_basis R i.
have hz : NX z = r/2.
  by rewrite /z inner_normZ euclidean_coordinate_unit_norm mulr1 ger0_norm ?divr_ge0 ?ltW ?ler0n.
have eC s : (C s) = [set x : T | NX (x-(0:T)) <= s].
  by apply/seteqP; split=> x /=; rewrite subr0.
have hzC : [set x : T | NX (x-(0:T)) <= r/2] z.
  by rewrite -eC; change (NX z <= r/2); rewrite hz.
have hAN : 0 <= A*P r (-1/2-m%:R/2)*E by rewrite !mulr_ge0 ?real_power_nonnegative.
have hBig := @mk2_7_6_quarter_ball_gradient_from_cutoff R m k (0:T) r
  (A*P r (-1/2-m%:R/2)*E) (B*P r (-(m%:R/2))*E) F V b z hr hAN hb hzC (hZ _ hz).
rewrite -!eC in hBig.
have h := (hBig hOn hOsc).2.2 N hN hComp.
have e : B*P r (-(m%:R/2))*E+2*(A*P r (-1/2-m%:R/2)*E)*P r (1/2) =
    (B+2*A)*P r (-(m%:R/2))*E.
  rewrite -[2*_*_]mulrA (@mk2_7_6_morrey_radius_scaling R r A E m hr).
  have eP : (-m%:R/2 : R) = -(m%:R/2) by rewrite mulNr.
  rewrite eP; ring.
by rewrite e in h.
Qed.
End QuarterBallEstimate.
