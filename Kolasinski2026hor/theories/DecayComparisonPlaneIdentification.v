(** Kolasiński, Lemmas 9.13, 9.16, and 9.17. Identify the
    projector of the derivative range with the tangent
    projector of the comparison graph. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP NormDifferentialLinear
  NormFiniteLinearBound FiniteCoordinates TangentConeUP GrassmannSubspaces GrassmannHomogeneousSpace
  PartialFunctionExtensionSealed PartialZeroExtension MetricSubsetBackground EuclideanHomOperator MeasureSubsetIntegral
  MeasureBoundGraphEquivalence SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardSubmanifoldCharts AllardSubmanifoldFields
  AllardGrassmannSubspaces AllardFiniteTangentProjector AllardVarifolds AllardLocalVarifolds.
From MK2 Require Import Section8GraphTangentAngle DecayComparisonChart HeightCylinderGeometry DecayExcess
  DecayLocalComparisonExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonPlaneIdentification.
Variables (R : realType) (m n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation HH := (Hom (E n) (E n)).
Local Notation projector := (is_orthogonal_projector (IP n) (@coordinate_basisP R n) m).
Variables (A : set (E m)) (p : Hom (E n) (E m)) (w : E m -> E n).
Local Notation M := (w @` A).
Local Notation V := (p @^-1` A).
Local Notation Tangent x := (norm_tangent_cone (N n) M (w x)).
Variables (x : E m) (Dw : Hom (E m) (E n)) (P : GA).
Local Notation S := (set_val P : HH).

Lemma mk2_9_13_comparison_graph_tangent_range :
  A x -> norm_class_all_orders (GN m) (GN n) A w ->
  (forall z, A z -> p (w z)=z) -> has_norm_differential (N m) (N n) A w x Dw ->
  forall z, Tangent x z <-> range Dw z.
Proof.
move=> Ax smooth section actual.
have Mx : M (w x) by exists x.
have Vx : V (w x) by change (A (p (w x))); rewrite section //.
have chart := @mk2_9_13_comparison_graph_open_chart R n m A p w (w x) smooth section Mx.
have phi0 := norm_class_continuous (submanifold_chart_phi_smooth chart 0%N).
have bounded_p := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have diff_p := @norm_differential_linear R (E n) (E m) (N n) (N m) (GN n) (GN m) V (w x) p
  (phi0 (w x) Vx).1 bounded_p.
have actual_at_px : has_norm_differential (N m) (N n) A w (p (w x)) Dw by rewrite section.
have [_ _ tangent_range] := submanifold_chart_tangent chart Mx Vx diff_p actual_at_px.
by move=> z; rewrite tangent_range.
Qed.

Theorem mk2_9_17_comparison_plane_is_tangent :
  A x -> norm_class_all_orders (GN m) (GN n) A w ->
  (forall z, A z -> p (w z)=z) -> has_norm_differential (N m) (N n) A w x Dw ->
  (forall v, S v=v <-> range Dw v) ->
  @mk2_plane_projection R n m (Tangent x)=S.
Proof.
move=> Ax smooth section actual fixed.
have tangent_range := mk2_9_13_comparison_graph_tangent_range Ax smooth section actual.
have fixed_at_tangent z : S z=z <-> Tangent x z by rewrite tangent_range; exact: fixed.
have [proj_t fix_t] := @mk2_plane_projectionP R n m (Tangent x) S (projection_grassmannP P) fixed_at_tangent.
have as_image (Q : HH) : projector Q -> forall z, (exists y, Q y=z) <-> Q z=z.
  move=> proj_Q z; split; last by move=> same; exists z.
  by move=> [y value]; rewrite -value; exact: (orthogonal_projector_idempotent proj_Q y).
apply: (@submanifold_tangent_projector_unique R n m M (w x)).
- split; first exact proj_t.
  by move=> z; rewrite (as_image _ proj_t) fix_t.
split; first exact: projection_grassmannP P.
by move=> z; rewrite (as_image _ (projection_grassmannP P)) fixed_at_tangent.
Qed.

Theorem mk2_9_14_comparison_uses_same_tangent_projector :
  A x -> norm_class_all_orders (GN m) (GN n) A w ->
  (forall z, A z -> p (w z)=z) -> has_norm_differential (N m) (N n) A w x Dw ->
  (forall v, S v=v <-> range Dw v) ->
  @allard_finite_tangent_projector R n m M (w x)=S.
Proof.
move=> Ax smooth section actual fixed.
have Mx : M (w x) by exists x.
have tangent_range := mk2_9_13_comparison_graph_tangent_range Ax smooth section actual.
have proj_S := projection_grassmannP P.
pose W := orthogonal_projector_image proj_S.
rewrite /allard_finite_tangent_projector.
apply: (@PartialFunctionExtension.laws (E n) HH (@allard_finite_tangent_projector_graph R n m M) 0 (w x) S).
split=> //; exists W; split.
  apply/seteqP; split=> z; rewrite /W tangent_range orthogonal_projector_imageE -fixed.
  - by move=> Hz; exists z.
  by move=> [y value]; rewrite -value (orthogonal_projector_idempotent proj_S).
rewrite -(grassmann_projection_image proj_S).
exact: grassmann_projectionP.
Qed.

End DecayComparisonPlaneIdentification.

Section DecayLocalComparisonByDifferential.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation projection P := (set_val (P : GA) : Hom (E n) (E n)).
Variables (U K : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E k)) (A : set (X k)) (w : E k -> E n).
Variables (Dw : E k -> Hom (E k) (E n)) (P : X k -> GA) (s : R).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (s/2) (s/2)).
Local Notation Vc := (@allard_local_base_cut R n k U V K).
Local Notation tilt := (fun z : GB => (@euclidean_operator_norm R n n (projection z.2-projection (P (p z.1))))^+2).

Theorem mk2_9_14_local_comparison_tilt_from_differentials :
  allard_local_varifold V -> compact K -> K `<=` U -> C `<=` K ->
  (forall z, C z -> A (p z)) -> norm_class_all_orders (GN k) (GN n) A w ->
  (forall x, A x -> p (w x)=x) ->
  (forall x, A x -> has_norm_differential (N k) (N n) A w x (Dw x)) ->
  (forall x y, A x -> projection (P x) y=y <-> range (Dw x) y) ->
  @mk2_9_8_psi R k l U T (0:X n) (s/2) V p A P =
  @mk2_9_8_normalised_excess R (s/2) k
    (measure_subset_upper_integral Vc (pi @^-1` C) (real_total_integrand tilt)).
Proof.
move=> is_V compact_K K_U C_K base smooth section actual fixed.
have chart z : C z -> A (p z) /\ @allard_finite_tangent_projector R n k (w @` A) (w (p z)) = projection (P (p z)).
  move=> Cz; have Az := base z Cz; split; first exact Az.
  exact: (@mk2_9_14_comparison_uses_same_tangent_projector R k n A p w (p z) (Dw (p z)) (P (p z))
    Az smooth section (actual _ Az) (fun y => fixed _ y Az)).
rewrite (@mk2_9_14_local_cylinder_tilt_agreement R k l U V T p A P K (w @` A) w s is_V compact_K K_U C_K chart).
congr (@mk2_9_8_normalised_excess R _ _ _).
apply: measure_upper_integral_graph_equivalent=> z value.
case: (pselect (C z.1))=> Cz.
- have inside : (pi @^-1` C) z := Cz.
  by rewrite !(partial_function_zero_extension_on _ _ _ inside) !real_total_integrand_graph (chart z.1 Cz).2.
have outside : ~ (pi @^-1` C) z := Cz.
by rewrite !(partial_function_zero_extension_off _ _ _ outside).
Qed.

End DecayLocalComparisonByDifferential.
