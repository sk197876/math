(** Kolasiński, the first estimate in Lemma 9.14. Remark 4.2
    of Kolasiński (2017) bounds the projection gap from the
    base plane by the slope of the graph tangent. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear InnerNorm InnerNormInequalities
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology EuclideanRectangularAdjoint OrthogonalMaps.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Kolasinski2017 Require Import GraphSlopeProjection.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPlaneGap.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation proj := (projection_grassmann R n k).
Variables (T S : proj) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (D : Hom (E k) (E l)).
Local Notation P := (set_val T : Hom (E n) (E n)).
Local Notation Q := (set_val S : Hom (E n) (E n)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph := (j+hom_comp i D).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation slope := (@euclidean_operator_norm R k l).

Theorem mk2_9_14_tangent_gap_le_slope :
  mk2_8_2_projections T p q ->
  (forall z, Q z = z <-> range graph z) ->
  onorm (Q-P) <= slope D.
Proof.
move=> frame tangent.
have menne := mk2_8_2_projections_menne frame.
have [orth_j [orth_i [_ [_ [jp [_ [pi0 [_ plane]]]]]]]] := mk2_9_2_comparison_frame frame.
pose eta := hom_comp i (hom_comp D p).
have eta_P z : eta (P z) = eta z by rewrite plane /eta !hom_compE jp.
have P_eta z : P (eta z) = 0 by rewrite plane /eta !hom_compE pi0 !(lin0 (hom_linear _)).
have graphE z : Q z = z <-> kolasinski_2017_linear_graph P eta z.
  rewrite tangent; split.
  - move=> [y _ <-]; exists (j y); split.
    + by rewrite plane hom_compE jp.
    by rewrite /eta hom_addE !hom_compE jp.
  - move=> [w [fixed ->]]; exists (p w); first exact I.
    have jw : j (p w) = w by move: fixed; rewrite plane hom_compE.
    by rewrite /eta hom_addE !hom_compE jw.
have gap := @kolasinski_2017_4_2_projection_gap R n k Q P eta
  (projection_grassmannP S) (projection_grassmannP T) eta_P P_eta graphE.
have slope0 : 0 <= slope D := hom_operator_norm_nonnegative (IP k) (IP l) (@coordinate_basisP R k) D.
have eta0 : 0 <= onorm eta := hom_operator_norm_nonnegative (IP n) (IP n) (@coordinate_basisP R n) eta.
have eta_bound : onorm eta <= slope D.
  apply: (@hom_operator_norm_least R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n)
    eta (slope D) slope0)=> z.
  rewrite /eta !hom_compE (orthogonal_map_norm (IP l) (IP n) orth_i).
  have size := @hom_operator_norm_bound R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) D (p z).
  exact: le_trans size (ler_wpM2l slope0 (menne_projection_contract menne z).1).
apply: le_trans _ eta_bound.
have gap0 : 0 <= onorm (Q-P) := hom_operator_norm_nonnegative (IP n) (IP n) (@coordinate_basisP R n) _.
rewrite -(ler_sqr gap0 eta0) gap.
have den0 : 0 < 1+(onorm eta)^+2 by have := sqr_ge0 (onorm eta); lra.
rewrite ler_pdivrMr //.
have den1 : 1 <= 1+(onorm eta)^+2 by rewrite lerDl sqr_ge0.
have scale := ler_wpM2l (sqr_ge0 (onorm eta)) den1.
by rewrite mulr1 in scale.
Qed.

End ComparisonPlaneGap.
