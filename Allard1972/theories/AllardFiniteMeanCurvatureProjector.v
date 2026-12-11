(** Allard (1972), 2.5(2), p. 424. Apply the normal-field
    identity to the normal projection of a constant vector.
    This expresses the mean-curvature pairing through the
    first differential of the tangent projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear BilinearNegation GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws FiniteCoordinates InnerNorm InnerNormInequalities HilbertFormCompactness
  EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanHomOperator HomSpaceTopology
  HomInner GrassmannHomogeneousSpace ModuleQuotient TangentConeUP EuclideanSubmanifoldUP
  RealNormUP NormDifferentialUP NormDifferentialLinear NormDifferentialFiniteCalculus NormDifferentialSubtraction
  NormRegularity NormRegularityOperations NormClassOneUP NormClassOneLinearPostcompose NormClassHigherDerivative
  NormClassZeroPostcompose NormClassZeroBilinear NormBoundedBilinearUP NormBoundedLinearTopology
  CurrentMapDifferential CurrentMapDifferentialNormContinuity.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector AllardFiniteMeanCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardFiniteMeanCurvatureProjector.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation T := (Hom E E).
Local Notation NT := (inner_norm (@euclidean_hom_inner_productP R n n)).
Local Notation hT := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation NO := (@euclidean_operator_norm R n n).
Local Notation hO := (@euclidean_operator_norm_is_norm R n n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation H := (hom_inner IP IP (@coordinate_basisP R n)).
Local Notation Tan := (norm_tangent_cone N).
Local Notation tau := (@allard_finite_tangent_projector R n k).
Local Notation ev v := (@HomMap R T E (fun S => S v) (asboolT (hom_eval_linear v))).

Local Lemma allard_projector_evaluation_bound v : norm_bounded_linear NT N (ev v).
Proof.
exists (N v); split; first exact: inner_norm_nonnegative.
move=> Q; change (N (Q v) <= N v * NT Q).
rewrite [N v * NT Q]mulrC.
apply: le_trans (@hom_operator_norm_bound R E E P P IP IP n _ (@coordinate_basisP R n) Q v) _.
change (NO Q * N v <= NT Q * N v).
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: (@euclidean_operator_le_hilbert_norm R n n Q).
Qed.

Theorem allard_2_5_2_mean_curvature_from_projector (M W : set E) (x h v : E)
    (S : E -> T) (D : Hom E T) :
  @is_euclidean_submanifold R n k 2 M -> M x ->
  (forall z, M z -> W z -> S z = tau M z) ->
  has_norm_differential N NT W S x D ->
  @allard_is_finite_mean_curvature R n k M x h ->
  let L := hom_comp (ev v) D in
  P v h = H L (tau M x).
Proof.
move=> manifold Mx agrees diff_S [normal identity] L.
pose G z := v-S z v.
have at_x : W x := norm_domain_interior_member hN (norm_differential_interior diff_S).
have G_normal z u : M z -> W z -> Tan M z u -> P u (G z) = 0.
  move=> Mz Wz Tu.
  have [_ [V [plane [_ perpendicular]]]] :=
    @allard_finite_tangent_projector_specification R n k M 2%N z isT manifold Mz.
  by rewrite /G (agrees z Mz Wz) (inner_symmetric IP u) perpendicular // -plane.
have diff_Sv := @norm_differential_postcompose R E T E N NT N hN W S x D (ev v) diff_S
  (allard_projector_evaluation_bound v).
have dj := @norm_differential_constant R E E N N hN hN W x v (norm_differential_interior diff_S).
have diff_G := @norm_differential_subtract R E E N N hN hN W (fun _ => v) (fun z => S z v) x 0 L dj diff_Sv.
rewrite sub0r in diff_G.
have projected_tangent : Tan M x (S x v).
  have [_ [V [plane [belongs _]]]] :=
    @allard_finite_tangent_projector_specification R n k M 2%N x isT manifold Mx.
  by rewrite (agrees x Mx at_x) plane; exact: belongs.
have pairing : P (G x) h = P v h.
  by rewrite /G (bilBl (inner_bilinear IP)) (normal _ projected_tangent) subr0.
have sign : hom_comp (-L) (tau M x) = -hom_comp L (tau M x).
  by apply: hom_ext=> u; rewrite !hom_compE -!scaleN1r !hom_scaleE.
have formula := identity W G (-L) G_normal diff_G.
rewrite sign (bilNl (inner_bilinear (hom_inner_productP IP IP (@coordinate_basisP R n)))) pairing in formula.
have projector := @allard_finite_tangent_projector_rank R n k M 2%N x isT manifold Mx.
have idempotent : hom_comp (hom_comp L (tau M x)) (tau M x) = hom_comp L (tau M x).
  by apply: hom_ext=> u; rewrite !hom_compE (orthogonal_projector_idempotent projector).
rewrite (allard_2_3_5 projector (hom_comp L (tau M x))).2 idempotent
  -(allard_2_3_5 projector L).2 in formula.
exact: esym (oppr_inj formula).
Qed.

Theorem allard_2_5_2_mean_curvature_pairing_continuous (M W : set E) (h : E -> E) (v : E)
    (S : E -> T) (D : E -> Hom E T) :
  @is_euclidean_submanifold R n k 2 M ->
  (forall z, M z -> W z -> S z = tau M z) ->
  is_norm_class_one_field N NT W S D ->
  (forall z, M z -> @allard_is_finite_mean_curvature R n k M z (h z)) ->
  exists g : E -> R^o, norm_class_zero N abs W g /\ (forall z, M z -> W z -> g z = P v (h z)).
Proof.
move=> manifold agrees smooth_S mean.
pose F x := S x v.
pose L x := hom_comp (ev v) (D x).
have smooth_F : is_norm_class_one_field N N W F L.
  exact: (@norm_class_one_linear_postcompose R E T E N NT N hN hN W S D (ev v) smooth_S
    (allard_projector_evaluation_bound v)).
have first : norm_class hN hN W F 1%N.
  apply/(@norm_class_firstP R E E N N hN hN W F); by exists L.
have operator_L : norm_class_zero N NO W L.
  apply: (norm_class_zero_domain_agreement _ (@current_class_one_differential_continuous R n n W F first))=> x Wx.
  exact: (@current_map_differential_unique R n n W F x (L x) (norm_class_one_differential smooth_F Wx)).
pose I := hom_of_linear (linear_id T).
have bounded_I : norm_bounded_linear NO NT I.
  exists (Num.sqrt (n%:R:R)); split; first exact: sqrtr_ge0.
  by move=> Q; rewrite hom_of_linearE; exact: euclidean_hilbert_le_dimension_operator_norm.
have hilbert_L : norm_class_zero N NT W L.
  have zero := @norm_class_zero_postcompose R E T T N NO NT hO W L I operator_L bounded_I.
  apply: (norm_class_zero_domain_agreement _ zero)=> x _.
  exact: hom_of_linearE.
have bounded_inner : norm_bounded_bilinear NT NT abs H.
  split; first exact: (inner_bilinear (hom_inner_productP IP IP (@coordinate_basisP R n))).
  exists 1; split; first exact: ler01.
  by move=> f g; rewrite mul1r; exact: (inner_cauchy (@euclidean_hom_inner_productP R n n) f g).
exists (fun x => H (L x) (S x)); split.
- exact: (@norm_class_zero_bilinear R E T T R^o N NT NT abs hT hT
    (@scalar_absolute_value_norm R) H bounded_inner W L S hilbert_L (norm_class_one_zero smooth_S)).
- move=> x Mx Wx; rewrite (agrees x Mx Wx); symmetry.
  exact: (@allard_2_5_2_mean_curvature_from_projector M W x (h x) v S (D x)
    manifold Mx agrees (norm_class_one_differential smooth_S Wx) (mean x Mx)).
Qed.

End AllardFiniteMeanCurvatureProjector.
