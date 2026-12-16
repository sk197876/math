(** MK2, Definition 3.6 and Remark 3.7. The ambient Euclidean tensor applies
    to curves on the submanifold, with its genuine path metric laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealMetricBackground ExtendedRealOrderTopology
  LipschitzUP LipschitzIntervalRetraction StieltjesSubstitution
  MetricCurveConcatenation MetricCurveConcatenationLaws
  RiemannianCurveCost RiemannianConstantTensor RiemannianCurveConstant
  RiemannianCurveReversal RiemannianCurveRetraction RiemannianCurveConcatenation
  RiemannianDistanceUP RiemannianDistance RiemannianDistanceApproximation.
From MK2 Require Import IntrinsicCurveLength IntrinsicDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicDistanceLaws.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation g := (@mk2_euclidean_tensor R n).
Local Notation hg := (riemannian_constant_tensor hP).
Variable M : set EM.

(** Source for [mk2_intrinsic_curve_ambient_admissible]: Federer
    3.2.46 as used in MK2 3.7. A curve on M is also an admissible
    competitor in the Euclidean ambient space. *)
Lemma mk2_intrinsic_curve_ambient_admissible x y (C : RM -> EM) a b :
  is_riemannian_admissible_curve M x y C a b ->
  is_riemannian_admissible_curve setT x y C a b.
Proof. by move=> [hab [hLip [hImage [hStart hEnd]]]]; repeat split=> //. Qed.

(** Source for [mk2_intrinsic_curve_concatenation]: apply the
    concatenation proof in Federer 3.2.46 to the Euclidean tensor
    and keep the original curve image in the submanifold, MK2 3.7. *)
Lemma mk2_intrinsic_curve_concatenation x y z (C D : RM -> EM) a b c d :
  is_riemannian_admissible_curve M x y C a b ->
  is_riemannian_admissible_curve M y z D c d ->
  exists F u v, is_riemannian_admissible_curve M x z F u v /\
    riemannian_curve_cost g F u v =
      riemannian_curve_cost g C a b + riemannian_curve_cost g D c d.
Proof.
move=> hC hD.
pose C0 := fun t : RM => C (segment_retraction a b t).
pose D0 := fun t : RM => D (segment_retraction c d t).
have [L [_ hL]] := hC.2.1.
have [K [_ hK]] := hD.2.1.
have hC0 := @metric_curve_retraction_lipschitz R [the metricType R of EM]
  C a b L hC.1 hL.
have hD0 := @metric_curve_retraction_lipschitz R [the metricType R of EM]
  D c d K hD.1 hK.
have hCA : forall t, M (C0 t) := metric_curve_retraction_image hC.1 hC.2.2.1.
have hDA : forall t, M (D0 t) := metric_curve_retraction_image hD.1 hD.2.2.1.
have hCAd := riemannian_retracted_curve_admissible hC.
have hDAd := riemannian_retracted_curve_admissible hD.
have hJoin : C0 b = D0 c := etrans hCAd.2.2.2.2 (esym hDAd.2.2.2.1).
have hCStart : C0 a = x := hCAd.2.2.2.1.
have hDEnd : D0 d = z := hDAd.2.2.2.2.
have [hAd hCost] := @riemannian_global_curves_concatenation R n setT g hg C0 D0
  a b c d L K hC0 hD0 (fun _ => I) (fun _ => I) hC.1 hD.1 hJoin.
change (is_riemannian_admissible_curve setT (C0 a) (D0 d)
  (metric_curve_concatenation C0 D0 b c) a (b+d-c)%R) in hAd.
rewrite hCStart hDEnd in hAd.
exists (metric_curve_concatenation C0 D0 b c),a,(b+d-c)%R; split.
- have [huv [hLip [_ [hStart hEnd]]]] := hAd.
  split=> //; split=> //; split; last by split.
  move=> t _; exact (@metric_curve_concatenation_image R E C0 D0 M b c hCA hDA t).
- have hCCost : riemannian_curve_cost g C0 a b = riemannian_curve_cost g C a b :=
    esym (@riemannian_retracted_curve_cost R n setT g hg x y C a b
      (mk2_intrinsic_curve_ambient_admissible hC)).
  have hDCost : riemannian_curve_cost g D0 c d = riemannian_curve_cost g D c d :=
    esym (@riemannian_retracted_curve_cost R n setT g hg y z D c d
      (mk2_intrinsic_curve_ambient_admissible hD)).
  by rewrite hCost hCCost hDCost.
Qed.

(** Source for [mk2_intrinsic_distance_self]: the constant curve
    in the definition of MK2 3.6 gives zero diagonal distance. *)
Lemma mk2_intrinsic_distance_self (x : EM) : M x -> mk2_intrinsic_distance M x x = 0.
Proof.
move=> hx; rewrite mk2_intrinsic_distance_federer; apply/eqP; rewrite eq_le.
rewrite riemannian_distance_nonnegative andbT.
have hC := @riemannian_constant_curve_admissible R n M x hx.
have hBound := riemannian_distance_curve_bound (riemannian_distance_laws M g x x) hC.
by rewrite (@riemannian_constant_curve_cost R n setT g hg x I 0%R 1%R) in hBound.
Qed.

(** Source for [mk2_intrinsic_distance_symmetric]: curve reversal
    in Federer 3.2.46 applies with the original submanifold image. *)
Lemma mk2_intrinsic_distance_symmetric (x y : EM) :
  mk2_intrinsic_distance M x y = mk2_intrinsic_distance M y x.
Proof.
rewrite !mk2_intrinsic_distance_federer.
have hOne (u v : EM) : riemannian_distance M g u v <= riemannian_distance M g v u.
  apply: (riemannian_distance_greatest (riemannian_distance_laws M g v u)).
  move=> C a b hC.
  have hReverse := riemannian_reversed_curve_admissible hC.
  have hBound := riemannian_distance_curve_bound (riemannian_distance_laws M g u v) hReverse.
  by rewrite (@riemannian_reversed_curve_cost R n setT g hg v u C a b
    (mk2_intrinsic_curve_ambient_admissible hC)) in hBound.
by apply/eqP; rewrite eq_le; apply/andP; split; exact: hOne.
Qed.

(** Source for [mk2_intrinsic_distance_triangle]: concatenate
    actual nearly minimizing curves as in Federer 3.2.46. The
    Euclidean tensor is defined in the ambient space and the two
    joined curves retain their original submanifold image. *)
Lemma mk2_intrinsic_distance_triangle (x y z : EM) :
  mk2_intrinsic_distance M x z <=
    mk2_intrinsic_distance M x y + mk2_intrinsic_distance M y z.
Proof.
rewrite !mk2_intrinsic_distance_federer.
have hXY0 := @riemannian_distance_nonnegative R n M g x y.
have hYZ0 := @riemannian_distance_nonnegative R n M g y z.
case hXY: (@riemannian_distance R n M g x y)=> [r| |] in hXY0 *.
- case hYZ: (@riemannian_distance R n M g y z)=> [s| |] in hYZ0 *.
  + apply/lee_addgt0Pr=> e he.
    have hHalf : (0 < e/2)%R by rewrite divr_gt0 // ltr0n.
    have [C [a [b [hC hNearC]]]] :=
      @riemannian_distance_finite_approximation R n M g x y r (e/2) hXY hHalf.
    have [D [c [d [hD hNearD]]]] :=
      @riemannian_distance_finite_approximation R n M g y z s (e/2) hYZ hHalf.
    have [F [u [v [hAd hCost]]]] := mk2_intrinsic_curve_concatenation hC hD.
    have hInf := riemannian_distance_curve_bound (riemannian_distance_laws M g x z) hAd.
    rewrite hCost in hInf; apply: le_trans hInf _.
    have hSum := leeD (ltW hNearC) (ltW hNearD).
    have eSum : ((r+e/2)+(s+e/2)=r+s+e)%R by lra.
    by rewrite -!EFinD eSum in hSum *.
  + by rewrite addey // leey.
  + by [].
- have hNotNeg : @riemannian_distance R n M g y z != -oo%E.
    apply/negP=> /eqP hBad; by rewrite hBad in hYZ0.
  by rewrite addye // leey.
- by [].
Qed.
End IntrinsicDistanceLaws.
