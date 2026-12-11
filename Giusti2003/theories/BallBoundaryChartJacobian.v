(** Giusti (2003), section 8.5, pp. 284–285, and Theorem 10.3, p. 352.
    The spherical chart preserves the tangential coordinates. Its
    differential reverses a vertical increment. These identities imply
    that the absolute Jacobian of the chart is one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology InnerNorm Hom TensorUP Bilinear RealNormUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialLine NormedCurveLinearMap
  FiniteCoordinates EuclideanCoordinateSplit EuclideanBallVolume EuclideanLinearMaps
  ExteriorDeterminant SubgraphShearDegree.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartJacobian.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation Z := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n.+1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n.+1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation tl := (@coordinate_tail R n).
Local Notation hd := (@coordinate_head R n).
Local Notation vin := (@coordinate_head_inclusion R n).
Variable r : R.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).

Lemma giusti_8_5_ball_chart_vertical_translation (x : X) (s : R) :
  chart (x+vin s) = chart x-vin s.
Proof.
have e : tl (vin s) = 0.
  apply/ffunP=> i; by rewrite /coordinate_tail /coordinate_head_inclusion !ffunE lift_eqF.
have eTail : tl (x+vin s) = tl x by rewrite linearD /= e addr0.
have eHead : hd (x+vin s) = hd x+s by rewrite linearD /= coordinate_headK.
rewrite /giusti_8_5_ball_boundary_chart /euclidean_split /= eTail eHead /euclidean_join /=.
have eSub (a b : R) : a-(b+s) = a-b-s by rewrite opprD addrA.
by rewrite eSub linearB addrA.
Qed.

Section Differential.
Variable x : X.
Variable D : Hom X X.
Hypothesis hD : has_norm_differential NX NX U chart x D.

Lemma giusti_8_5_ball_chart_differential_tail v : tl (D v) = tl v.
Proof.
pose T := @HomMap R X Z tl (introT (asboolP _) (@coordinate_tail_linear R n)).
have hT : norm_bounded_linear NX NZ T.
  exists 1; split; first exact: ler01.
  move=> w; rewrite mul1r -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
  have he := @euclidean_join_norm R n (tl w) (hd w).
  have e : @euclidean_join R n (tl w,hd w) = w := @euclidean_splitK R n w.
  rewrite e !inner_norm_topologyE in he.
  by rewrite he lerDl sqr_ge0.
have [_ hLimit] := norm_differential_line hNX hNX hD v.
apply: (subgraph_punctured_constant hNZ (punctured_norm_limit_bounded_linear hNX hT hLimit)).
move=> t ht.
change (tl (t^-1 *: (chart (x+t*:v)-chart x)) = tl v).
have e : tl (x+t*:v)-tl x = t*:tl v.
  rewrite (linD (@coordinate_tail_linear R n)) (linZ (@coordinate_tail_linear R n)).
  by rewrite addrAC subrr add0r.
by rewrite linearZ linearB /= !giusti_8_5_ball_boundary_chart_tail e scalerA mulVf // scale1r.
Qed.

Lemma giusti_8_5_ball_chart_differential_vertical s : D (vin s) = -vin s.
Proof.
have [_ hLimit] := norm_differential_line hNX hNX hD (vin s).
apply: (subgraph_punctured_constant hNX hLimit)=> t ht.
rewrite -linearZ /= giusti_8_5_ball_chart_vertical_translation addrAC subrr add0r.
by rewrite linearZ /= scalerN scalerA mulVf // scale1r.
Qed.

Theorem giusti_8_5_ball_chart_differential_involutive : involutive D.
Proof.
move=> v.
have ht : tl (D v-v) = 0 by rewrite linearB /= giusti_8_5_ball_chart_differential_tail subrr.
have he : D v-v = vin (hd (D v-v)).
  by rewrite -[LHS]coordinate_decomposition ht linear0 addr0.
have hv : D v = v + vin (hd (D v-v)) by rewrite -he addrC subrK.
transitivity (D (v+vin (hd (D v-v)))); first exact: (congr1 (fun z : X => D z) hv).
rewrite linearD /= giusti_8_5_ball_chart_differential_vertical.
by rewrite -he opprB addrC subrK.
Qed.

Theorem giusti_8_5_ball_chart_absolute_jacobian : `|euclidean_det (hom_as_linear D)| = 1.
Proof.
pose L := hom_as_linear D.
have e : euclidean_det (linear_comp L L) = euclidean_det (linear_id X).
  apply: det_ext=> v; change (D (D v) = v).
  exact: giusti_8_5_ball_chart_differential_involutive.
move: e; rewrite euclidean_det_comp euclidean_det_id -expr2=> e.
apply/eqP; rewrite -sqr_norm_eq1; exact/eqP.
Qed.
End Differential.
End BoundaryChartJacobian.
