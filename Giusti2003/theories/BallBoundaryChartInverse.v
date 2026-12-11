(** Giusti (2003), section 8.5, pp. 284–285, and Theorem 10.3, p. 352.
    The derivative of the inverse chart is the inverse linear map
    of the derivative of the chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  Hom TensorUP RealNormUP HilbertFormCompactness NormDifferentialUP
  NormRegularity NormClassOneUP NormDifferentialChain NormDifferentialLinear
  NormDifferentialLocal NormDifferentialDirectional.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartInverse.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation N := (inner_norm (@euclidean_inner_productP R n.+1)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n.+1)).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).

Theorem giusti_8_5_ball_chart_inverse_differential :
  exists D : X -> Hom X X, is_norm_class_one_field N N U chart D /\
    forall x, U x -> cancel (D x) (D (chart x)) /\ cancel (D (chart x)) (D x).
Proof.
have [D hD] := (proj1 (@norm_class_firstP R X X N N hN hN U chart))
  (@giusti_8_5_ball_boundary_chart_regular R n r hr 1).
exists D; split=> //.
pose J : Hom X X := hom_of_linear (linear_id X).
have hJ : norm_bounded_linear N N J.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite /J hom_of_linearE mul1r.
have hComp x : U x -> cancel (D x) (D (chart x)).
  move=> hx.
  have hC := @giusti_8_5_ball_boundary_chart_strip R n r x hx.
  have d1 := @norm_class_one_differential R X X N N U chart D hD x hx.
  have d2 := @norm_class_one_differential R X X N N U chart D hD (chart x) hC.
  have hChain := @norm_differential_chain R X X X N N N hN hN hN U U chart chart x
    (D x) (D (chart x)) d1 d2.
  have hLocal := @norm_differential_restrict R X X N N _ U _ x _
    (fun y hy => conj hy (@giusti_8_5_ball_boundary_chart_strip R n r y hy))
    (norm_differential_interior d1) hChain.
  have hId := @norm_differential_linear R X X N N hN hN U x J (norm_differential_interior d1) hJ.
  have hId' := @norm_differential_domain_agreement R X X N N hN U J
    (fun y => chart (chart y)) x J
    (fun y _ => esym (@giusti_8_5_ball_boundary_chart_involutive R n r y)) hId.
  have e := @norm_differential_unique R X X N N hN hN U (fun y => chart (chart y))
    x _ J hLocal hId'.
  move=> y; by rewrite -hom_compE e /J hom_of_linearE.
move=> x hx; split; first exact: hComp.
have h := hComp (chart x) (@giusti_8_5_ball_boundary_chart_strip R n r x hx).
by rewrite giusti_8_5_ball_boundary_chart_involutive in h.
Qed.
End BoundaryChartInverse.
