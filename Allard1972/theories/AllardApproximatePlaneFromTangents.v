(** Allard (1972), end of the proof of 5.5(1), p. 451.
    If every tangent has the same plane, the approximate
    tangent cone lies in that plane. Use closed cones
    separated from the plane away from the origin. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom HomSpaceTopology EuclideanHomOperator FiniteCoordinates TensorUP Bilinear
  NormMetricScaleContinuity MetricDensities MetricClosedBalls MeasureApproximateTangentUP RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostBasic HausdorffMeasure HausdorffCountableNull.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardVarifoldBlowup AllardVarifoldTangents AllardPlaneCarrier AllardRadialCumulativeMeasures
  AllardTangentConeExclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximatePlaneFromTangents.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Variables (V : set GB -> \bar R) (a : X) (d : R).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation mu := (varifold_weight V).

Theorem allard_5_5_approximate_tangent_subset :
  (0 < k)%N -> is_varifold V -> (upper_metric_density k mu a < +oo)%E ->
  (forall W, varifold_tangents V a W ->
    forall A, W A = (d%:E * @set_varifold R n k F A)%E) ->
  measure_approximate_tangent_cone hN mu k a `<=` F.
Proof.
move=> k0 is_V upper every_tangent v tangent.
apply: contrapT=> off_plane.
have gap0 : 0 < N (v-P v).
  rewrite inner_norm_gt0; apply/eqP=> equal; apply: off_plane.
  change (P v = v); apply: esym; exact: subr0_eq equal.
have denom0 : 0 < N v+1 by have := inner_norm_nonnegative IP v; lra.
pose e := N (v-P v)/(N v+1).
have e0 : 0 < e := divr_gt0 gap0 denom0.
have gap : e*N v < N (v-P v).
  have equal : e*(N v+1) = N (v-P v) by rewrite /e divfK ?gt_eqF.
  rewrite mulrDr mulr1 in equal; lra.
pose difference (x : X) := N (x-P x)-e*N x.
pose D := [set x : X | 0 <= difference x].
have cont_residual : continuous (fun x : X => (x-P x : X)).
  pose B := hom_of_linear (linear_id E)-P.
  have equal : (fun x : X => (x-P x : X)) = (B : X -> X).
    by apply: funext=> x; rewrite /B hom_addE hom_of_linearE -[(- P)]scaleN1r hom_scaleE scaleN1r.
  rewrite equal.
  have norm0 := hom_operator_norm_nonnegative IP IP (@coordinate_basisP R n) B.
  apply: (@metric_fixed_lipschitz_continuous R X X _ (euclidean_operator_norm B) norm0)=> x y.
  rewrite !inner_metric_distanceE -(linB (hom_linear B)).
  exact: hom_operator_norm_bound.
have cont_first : continuous (fun x : X => (N (x-P x) : S)).
  move=> x; exact: continuous_comp (@cont_residual x) (@allard_base_radius_continuous R n (x-P x)).
have cont_second : continuous (fun x : X => (e*N x : S)).
  move=> x.
  have constant : @continuous_at X S x (fun _ => e).
    exact: (@cvg_cst S e X (nbhs x) (nbhs_filter x)).
  exact: (@continuousM R X (fun _ => e) N x constant (@allard_base_radius_continuous R n x)).
have cont_diff : continuous (difference : X -> S).
  move=> x; exact: (@continuousB R R^o X _ _ x (@cont_first x) (@cont_second x)).
have closed_D : closed D.
  exact: (@preimage_closed X S difference [set t : S | 0 <= t] (fun x _ => @cont_diff x)
    (@closed_ge R 0)).
have conical c x : 0 < c -> (D (c *: x) <-> D x).
  move=> c0; rewrite /D /difference /= linearZ.
  change ((0 <= N (c *: x-c *: P x)-e*N (c *: x)) <-> 0 <= N (x-P x)-e*N x).
  by rewrite -scalerBr !inner_normZ (gtr0_norm c0) mulrCA -mulrBr
    -[0 in leLHS](mulr0 c) (ler_pM2l c0).
have inside_D : interior D v.
  pose A := difference @^-1` [set t : S | 0 < t].
  have open_A : open A.
    apply: open_comp; last exact: (@open_gt R 0).
    by move=> x _; exact: (@cont_diff x).
  have in_A : A v.
    change (is_true (0 < N (v-P v)-e*N v)).
    by rewrite subr_gt0.
  have A_D : A `<=` D by move=> x hx; exact: ltW hx.
  exact: (filterS A_D (open_nbhs_nbhs (conj open_A in_A))).
have null_tangent W : varifold_tangents V a W ->
  varifold_weight W (D `&` metric_closed_ball (0:X) 1) = 0%E.
  move=> tangent_W.
  have plane_eq : W = fun A => (d%:E * @set_varifold R n k F A)%E.
    by apply: funext=> A; exact: every_tangent.
  pose K := D `&` metric_closed_ball (0:X) 1.
  have intersection : F `&` K `<=` [set (0:X)].
    move=> x [Fx [Dx _]].
    change (P x = x) in Fx.
    rewrite /D /difference /= Fx subrr inner_norm0 sub0r oppr_ge0 in Dx.
    have norm_x : N x = 0.
      apply/le_anti/andP; split; last exact: inner_norm_nonnegative.
      by move: Dx; rewrite -[0 in leRHS](mulr0 e) ler_pM2l.
    change (x = (0:X)); apply/eqP.
    by rewrite -(inner_norm_eq0 IP) norm_x.
  have weight := @set_varifold_weight R n k F (@allard_plane_carrier_rectifiable R n k T k0).
  change (W ((@grassmann_bundle_point R n k) @^-1` K) = 0%E).
  rewrite plane_eq.
  change ((d%:E * varifold_weight (@set_varifold R n k F) K)%E = 0%E).
  rewrite weight /measure_restrict.
  have null := @hausdorff_positive_degree_singleton_zero R X k 0 k0.
  by rewrite (measure_null_subset (@hausdorff_measure_is_measure R X k) intersection null) mule0.
exact: (@allard_5_5_exclude_cone_interior R n k V a D is_V upper
  closed_D conical null_tangent v inside_D tangent).
Qed.

End ApproximatePlaneFromTangents.
