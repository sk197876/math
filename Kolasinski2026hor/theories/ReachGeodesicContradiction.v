(** MK2, Corollary 3.17. A second nearest point lies in the
    open larger tangent ball. A sufficiently short geodesic
    from the first point cannot reach the second there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanBlockLinearMaps RealNormUP HilbertFormCompactness
  InnerProductUP NormalConeUP TangentConeUP TangentConeBasic InnerNearestUP
  RealMetricBackground MetricClosedBalls.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal ReachDefinition.
From MK2 Require Import PositiveCosineZero GeodesicCurves GeodesicTangentBall ShapeOperatorContraction
  IntervalDerivative RelativeIntervalCurve.
From MK2 Require Import ReachBallGeometry ReachGraphCharts ReachGraphSegments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGeodesicContradiction.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation P := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Nor M z := (inner_normal_cone NX P M z).
Local Notation Tan M z := (norm_tangent_cone NX M z).
Local Notation D := (@mk2_real_interval_derivative R X NX (inner_norm_real_norm hX)).
Local Notation form := (@is_local_second_fundamental_form R (m+q)).
Local Notation pi := (@mk2_pi R).

Lemma mk2_nearest_graph_competitor_geometry (A U : set V) (f : V -> W)
    (a b : V) (y : E) (rho : R) :
  A a -> A b -> Iota f a != Iota f b -> U `<=` A ->
  is_inner_nearest hX y (Iota f @` A) (Iota f a) ->
  NX (y-Iota f b) <= NX (y-Iota f a) ->
  NX (y-Iota f a) < rho ->
  exists nu : E,
    NX nu = 1 /\ Nor (Iota f @` U) (Iota f a) (rho*:nu) /\
    ball (Iota f a+rho*:nu : E) rho (Iota f b) /\ NV (b-a) < 2*rho.
Proof.
move=> ha hb hab hUA hNear hClose hR.
pose d := NX (y-Iota f a).
have hd : 0 < d.
  rewrite /d lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0 subr_eq0.
  apply/eqP=> he.
  have h := hClose.
  rewrite he subrr inner_norm0 in h.
  have hEq : Iota f a-Iota f b=0.
    by apply/eqP; rewrite -(@inner_norm_eq0 R X P hX) eq_le h inner_norm_nonnegative.
  by move/eqP: hEq; rewrite subr_eq0 (negPf hab).
have hr : 0 < rho := lt_trans hd hR.
pose nu : E := d^-1 *: (y-Iota f a).
have hN : NX nu = 1.
  by rewrite /nu (real_seminorm_scale (inner_norm_real_norm hX).1) normfV
    (ger0_norm (ltW hd)) -/d mulVf ?gt_eqF.
have hY : Iota f a+d*:nu=y by rewrite /nu scalerA mulfV ?gt_eqF // scale1r addrC subrK.
have hBA : Iota f b != Iota f a by rewrite eq_sym.
have [hOpen hDist] := @mk2_internally_tangent_ball_exclusion R (m+q)
  (Iota f a) (Iota f b) nu d rho hd hR hN hBA ltac:(by rewrite hY).
exists nu; split=> //.
split.
- have hNor := @federer1959_nearest_point_normal R (m+q) (Iota f @` A) y (Iota f a) hNear.
  have hSub : Iota f @` U `<=` Iota f @` A.
    by move=> z [x hx <-]; exists x; first exact: hUA hx.
  move=> w hw.
  have h := hNor w (@norm_tangent_mono R X NX _ _ _ hSub w hw).
  rewrite /nu (bilZl (inner_bilinear hX)) (bilZl (inner_bilinear hX)).
  change (rho*(d^-1*P (y-Iota f a) w)<=0).
  have hi : 0<=d^-1 by rewrite invr_ge0; exact: ltW hd.
  exact: mulr_ge0_le0 (ltW hr) (mulr_ge0_le0 hi h).
- split.
  + rewrite ballEmdist.
    exact hOpen.
  + exact: le_lt_trans (mk2_graph_chord_base_bound f b a) hDist.
Qed.

Lemma mk2_no_nearby_geodesic_competitor (M : set E) (I : set R^o)
    (c : R^o -> E) (B : E -> E -> E -> E) (a b nu : E) (rho ell : R) :
  0 < rho -> 0 <= ell -> ell <= pi*rho ->
  NX nu = 1 -> Nor M a (rho*:nu) ->
  @mk2_3_14_geodesic_curve R (m+q) m M I c ->
  I 0 -> I ell -> c 0=a -> c ell=b ->
  (forall z, M z -> form M z (B z) /\
    (mk2_second_fundamental_form_norm (Tan M z) (B z) <= (rho^-1)%:E)%E) ->
  (forall t, I t -> NX (D I c t) = 1) ->
  ~ ball (a+rho*:nu : E) rho b.
Proof.
move=> hr hEll hLength hNu hNor hGeo h0 ht ha hb hForm hSpeed.
have hN : NX (rho*:nu)=rho.
  by rewrite (real_seminorm_scale (inner_norm_real_norm hX).1) (ger0_norm (ltW hr)) hNu mulr1.
have hn : NX (rho*:nu) != 0 by rewrite hN gt_eqF.
have hB z (hz : M z) : form M z (B z) /\
    (mk2_second_fundamental_form_norm (Tan M z) (B z) <= ((NX (rho*:nu))^-1)%:E)%E.
  by rewrite hN; apply: hForm.
have hT : ell<=pi*NX (rho*:nu) by rewrite hN.
have hOut := @mk2_3_15_geodesic_leaves_ball R (m+q) m M I c B a (rho*:nu)
  hGeo h0 ha hNor hn hB hSpeed ell ht hEll hT.
by rewrite hN hb in hOut.
Qed.
End ReachGeodesicContradiction.
