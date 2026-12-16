(** Santilli (2019), sufficiency in Remark 3.16. Use the
    zero polynomial over the tangent plane. The cylinder
    mass bound and the vanishing normal height tails give
    Definition 3.8 at order (1,0). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductRestriction
  GrassmannSubspaces ModuleQuotient SubspaceCarrier Hom NormDifferentialUP PolynomialFunctions PolynomialRepresentations
  MetricClosedBalls HausdorffMeasure EuclideanBallVolume MeasureUP MeasureBasic ExtendedRealBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximatePlaneModel.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m) (dim : (m <= n)%N).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation S := (set_val T : Hom (R_n R n) (R_n R n)).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hQ := (orthogonal_projector_perp_is_orthogonal_projector dim hS).
Local Notation U := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hQ)).
Local Notation V := (subspace_space U).
Local Notation Z := (subspace_space W).
Local Notation NV := (inner_norm (restricted_inner_productP IP U)).
Local Notation NZ := (inner_norm (restricted_inner_productP IP W)).
Local Notation graph := (@santilli_3_8_polynomial_graph R n m T dim (0:PolynomialFunction V Z)).
Local Notation distance := (@santilli_3_8_graph_distance R n m T dim (0:PolynomialFunction V Z)).
Local Notation B := (@metric_closed_ball R X (0:X)).
Local Notation omega := (@euclidean_unit_ball_volume R m).

Theorem santilli_3_16_plane_candidate (A : set X) :
  @santilli_3_8_cylinder_mass R n m T A ->
  (forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (H (A `&` (B r `&` [set z | (e*r < N (Q z))%R])) <= (eta*r^+m)%:E)%E) ->
  @santilli_3_8_candidate R n m T dim A 0 1 0 (0:PolynomialFunction V Z).
Proof.
move=> lower tails.
have measure_H := @hausdorff_measure_is_measure R X m.
have zero_poly x : (0:PolynomialFunction V Z) x = 0 by [].
have dist_bound x : (distance x <= (N (Q x))%:E)%E.
  have in_U : U (S x) by apply/(orthogonal_projector_imageE hS (S x)); exists x.
  have graph_S : graph (S x).
    pose u : V := @SubspaceVector R _ U (S x) (asboolT in_U).
    exists u; first exact I.
    by rewrite zero_poly linear0 addr0.
  have delta : x-S x = Q x by rewrite orthogonal_projector_perpE.
  rewrite -delta; apply: ereal_inf_lbound.
  by exists (S x).
have A0 : (fun x : X => x-0) @` A = A.
  apply/seteqP; split=> x; first by move=> [y Ay <-]; rewrite subr0.
  by move=> Ax; exists x=> //; rewrite subr0.
rewrite /santilli_3_8_candidate A0; split.
- by rewrite (@polynomial_degree_zero R V Z (@pchar_num R)) leq0n.
- exact: zero_poly.
- constructor.
  + by exists 1; split; [exact: ltr01|].
  + exists 0; split; first exact: lexx 0.
    by move=> x; rewrite hom_zeroE inner_norm0 mul0r.
  move=> e e0; exists 1; split; first exact: ltr01.
  move=> h _ _; rewrite !zero_poly hom_zeroE !subrr inner_norm0.
  exact: mulr_ge0 (ltW e0) (inner_norm_nonnegative _ _).
- exact lower.
split; last by move=> impossible; rewrite ltxx in impossible.
move=> e e0.
pose ratio := @santilli_3_8_bad_ratio R n m T dim A (0:PolynomialFunction V Z) (fun r => e*r^+1).
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have denominator0 r : 0 < r -> 0 < omega*r^+m by move=> r0; exact: mulr_gt0 omega0 (exprn_gt0 m r0).
have ratio0 r : 0 < r -> (0 <= ratio r)%E.
  move=> r0; rewrite /ratio /santilli_3_8_bad_ratio inver ?gt_eqF ?denominator0 //.
  apply: mule_ge0; first exact: measure_nonnegative.
  by rewrite lee_fin invr_ge0 ?ltW ?denominator0.
have lo0 := @positive_radius_lower_nonnegative R ratio ratio0.
have ordered := @positive_radius_limits_ordered R ratio.
have up0 : (positive_radius_upper_limit ratio <= 0)%E.
  apply/lee_addgt0Pr=> eta eta0; rewrite add0e; apply: ltW.
  apply: (@positive_radius_upper_lt_iff R ratio eta%:E).2.
  have eta_half : 0 < omega*(eta/2) by rewrite mulr_gt0 // divr_gt0 ?ltr0n.
  have [d [d0 bounds]] := tails e (omega*(eta/2)) e0 eta_half.
  exists d; split=> //.
  have eta_mid : ((eta/2)%:E < eta%:E)%E.
    by rewrite lte_fin ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n.
  apply: le_lt_trans _ eta_mid.
  apply: extended_real_sup_least=> y [r [/[dup] within /andP[r0 _] ->]].
  have measured_bound := bounds r within.
  have inside : A `&` B r `&` [set z | ((e*r^+1)%:E < distance z)%E] `<=`
      A `&` (B r `&` [set z | e*r < N (Q z)]).
    move=> z [[Az Bz] far]; split=> //; split=> //.
    change (is_true ((e*r^+1)%:E < distance z)%E) in far.
    by move: (lt_le_trans far (dist_bound z)); rewrite lte_fin expr1.
  have comparison := le_trans (@measure_mono R X H measure_H _ _ inside) measured_bound.
  have den := denominator0 r r0.
  rewrite /ratio /santilli_3_8_bad_ratio -/omega inver (gt_eqF den) (lee_pdivrMr _ _ den) -EFinM.
  apply: le_trans comparison _; rewrite lee_fin.
  have factor : omega*(eta/2)*r^+m = (eta/2)*(omega*r^+m) by ring.
  by rewrite factor.
split; apply/eqP; rewrite eq_le.
- by rewrite up0 (le_trans lo0 ordered).
by rewrite (le_trans ordered up0) lo0.
Qed.

End ApproximatePlaneModel.
