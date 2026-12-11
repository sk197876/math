(** Giusti (2003), section 8.5, pp. 284–285, and Theorem 10.3, p. 352.
    The spherical chart has a uniform lower bound on the adjoint of
    its inverse differential. The transformed coefficient therefore
    has a uniform Legendre bound on the smaller strip. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  EuclideanRectangularAdjoint InnerMetric InnerNorm InnerNormInequalities InnerProductUP
  AdjointLaws HilbertFormCompactness Hom SymmetricForms EllipticSystemForms
  CriticalLocalDerivativeBound NormDifferentialUP.
From Giusti2003 Require Import BoundaryFlatteningForms BallBoundaryCharts
  BallBoundaryChartRegularity BallBoundaryChartLipschitz BallBoundaryChartJacobian.
From Giusti2003 Require Import BallBoundaryChartImage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartCoefficient.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation H := (Hom X Y).
Local Notation r1 := (@euclidean_rank_one_hom R n.+1 k).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Variable x : X.
Variable D : Hom X X.
Hypothesis hDiff : has_norm_differential NX NX U chart x D.
Hypothesis hx : small x.
Local Notation adj := (euclidean_rectangular_adjoint D).

Lemma giusti_8_5_spherical_differential_norm v : NX (D v) <= 3*NX v.
Proof.
apply: (@critical_local_lipschitz_differential_bound R X X NX NX hNX hNX U small chart x D 3
  hDiff (@giusti_8_5_smaller_strip_interior R n r x hx)).
move=> y z hy hz.
have h := (@giusti_8_5_ball_chart_lipschitz R n r hr).2 y z hy hz.
by rewrite !inner_metric_distanceE in h.
Qed.

Lemma giusti_8_5_spherical_adjoint_norm v : NX (adj v) <= 3*NX v.
Proof.
case: (eqVneq (adj v) 0)=> [->|hNe].
- by rewrite inner_norm0 mulr_ge0 ?ler0n ?inner_norm_nonnegative.
have hPos : 0 < NX (adj v) by rewrite inner_norm_gt0.
have h := @inner_cauchy_upper R X (@euclidean_inner_product R n.+1) hX (D (adj v)) v.
have e : @euclidean_inner_product R n.+1 (D (adj v)) v = (NX (adj v))^+2.
  rewrite -(@euclidean_rectangular_adjoint_pairing R n.+1 n.+1 D (adj v) v).
  exact: esym (@inner_norm_sqr R X (@euclidean_inner_product R n.+1) hX (adj v)).
rewrite e in h.
have hB := le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX v) _ _
  (giusti_8_5_spherical_differential_norm (adj v))).
by rewrite expr2 [3*NX (adj v)]mulrC -mulrA ler_pM2l // in hB.
Qed.

Lemma giusti_8_5_spherical_adjoint_lower v : 3^-1*NX v <= NX (adj v).
Proof.
have hK : adj (adj v) = v.
  apply: (inner_vectors_ext hX)=> w.
  by rewrite !euclidean_rectangular_adjoint_pairing (@giusti_8_5_ball_chart_differential_involutive R n r x D hDiff).
have hB := giusti_8_5_spherical_adjoint_norm (adj v).
rewrite hK in hB.
by rewrite mulrC ler_pdivrMr ?ltr0n // mulrC.
Qed.

Theorem giusti_8_5_spherical_transformed_legendre (A : S_m H R^o 2) (c : R) :
  0 <= c ->
  (forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (r1 v w) (r1 v w)) ->
  forall v w, c*(3^-1)^+2*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value (giusti_8_5_transformed_form A D 1) (r1 v w) (r1 v w).
Proof.
move=> hc hA v w.
have hA3 : (0:R) <= 3^-1 by rewrite invr_ge0 ler0n.
have h := @giusti_8_5_transformed_legendre R n.+1 k A D 1 c 3^-1
  ler01 hc hA3 giusti_8_5_spherical_adjoint_lower hA v w.
by rewrite mul1r in h.
Qed.
End BoundaryChartCoefficient.
