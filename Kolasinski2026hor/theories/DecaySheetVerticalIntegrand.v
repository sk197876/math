(** Kolasiński, Lemma 9.18. Bound the vertical first-variation
    integrand by the base dimension times the operator norm of the
    test differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities OrthonormalFamilies OrthogonalMaps EuclideanRectangularAdjoint
  EuclideanHomOperator HomSpaceTopology FiniteCoordinates.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors AllardFirstVariation.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetVerticalIntegrand.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation onorm := (@euclidean_operator_norm R k l).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation i := (euclidean_rectangular_adjoint q).

Theorem mk2_9_18_vertical_variation_integrand_bound (D : E n -> Hom (E n) (E n)) (z : GB)
    (H : Hom (E k) (E l)) :
  mk2_8_2_projections T p q -> D z.1 = hom_comp i (hom_comp H p) ->
  `|simplified_first_variation_integrand D z| <= k%:R*onorm H.
Proof.
move=> frame vertical.
have [_ [orthogonal_i _]] := mk2_9_2_comparison_frame frame.
have [u [orthonormal projector]] := projection_grassmann_frame z.2.
rewrite /simplified_first_variation_integrand projector frame_projector_hom_inner.
apply: le_trans (ler_norm_sum _ _ _) _.
have term a : `|euclidean_inner_product (D z.1 (u a)) (u a)| <= onorm H.
  have unit : N n (u a) = 1.
    apply: (@inner_norm_value R (E n) _ (IP n) (u a) 1 ler01).
    by rewrite orthonormal eqxx expr1n.
  have Cauchy := inner_cauchy (IP n) (D z.1 (u a)) (u a).
  rewrite unit mulr1 vertical !hom_compE (orthogonal_map_norm (IP l) (IP n) orthogonal_i) in Cauchy.
  have H0 : 0 <= onorm H := hom_operator_norm_nonnegative _ _ _ _.
  have p_size : N k (p (u a)) <= 1.
    by rewrite -unit; exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (u a)).1.
  have H_size := @hom_operator_norm_bound R (E k) (E l) _ _ (IP k) (IP l) k _
    (@coordinate_basisP R k) H (p (u a)).
  rewrite vertical !hom_compE.
  apply: le_trans Cauchy (le_trans H_size _).
  by have bound := ler_wpM2l H0 p_size; rewrite mulr1 in bound.
have h : \sum_a `|euclidean_inner_product (D z.1 (u a)) (u a)| <= \sum_(a < k) onorm H.
  by apply: ler_sum=> a _; exact: term a.
by move: h; rewrite sumr_const card_ord mulr_natl.
Qed.

End DecaySheetVerticalIntegrand.
