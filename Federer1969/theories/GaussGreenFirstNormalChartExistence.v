(** Federer (1969), 4.1.31, p. 391:
    obtain first-coordinate tangent coordinates
    from 3.1.21 and the adapted
    block chart of 3.1.19. The
    already public coordinate interchange sends
    its final one-dimensional block to
    the first original coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormFiniteLinearBound InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ModuleQuotient GrassmannSubspaces
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianSwap
  EuclideanCartesianSwapLinear SubspaceBlockChartUP SubspaceBlockChart
  TangentConeUP EuclideanSubmanifoldUP SubmanifoldTangentPlane
  GaussGreenFirstNormalChartUP GaussGreenHalfBoxProductGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [gauss_green_first_normal_chart_exists]:
    a class-one hypersurface has the
    actual first-coordinate tangent normal form
    used in 4.1.31, p. 391.
    The basis choice proves existence
    and is not exposed as
    an extra final hypothesis. *)
Theorem gauss_green_first_normal_chart_exists
    (R : realType) j (B : set (R_n R (j+1)%N)) b :
  @is_euclidean_submanifold R (j+1)%N j 1%N B -> B b ->
  exists beta gamma,@is_gauss_green_first_normal_chart R j B b beta gamma.
Proof.
move=> hB hb.
pose X := R_n R (j+1)%N.
pose Y := R_n R j.+1.
pose NX := inner_norm (@euclidean_inner_productP R (j+1)%N).
pose NY := inner_norm (@euclidean_inner_productP R j.+1).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R j.+1).
have [G hG] := @submanifold_tangent_plane R (j+1)%N j 1%N B b (leqnn 1%N) hB hb.
have [a [c hChart]] := @subspace_block_chart_exists R j 1%N G.
pose S := @euclidean_cartesian_swap_map R j 1%N.
pose Q := @euclidean_cartesian_swap_map R 1%N j.
pose beta := hom_comp S a.
pose gamma := hom_comp c Q.
have hLeft : cancel beta gamma.
  move=> x; rewrite /beta /gamma !hom_compE.
  change (c (@euclidean_cartesian_swap R 1%N j
    (@euclidean_cartesian_swap R j 1%N (a x)))=x).
  rewrite (@euclidean_cartesian_swapK R j 1%N (a x)); exact: (subspace_chart_forward_inverse hChart x).
have hRight : cancel gamma beta.
  move=> y; rewrite /beta /gamma !hom_compE.
  change (@euclidean_cartesian_swap R j 1%N
    (a (c (@euclidean_cartesian_swap R 1%N j y)))=y).
  rewrite (subspace_chart_backward_inverse hChart (@euclidean_cartesian_swap R 1%N j y)).
  exact: (@euclidean_cartesian_swapK R 1%N j y).
exists beta,gamma; constructor.
- exact: (@norm_finite_linear_bounded R X Y NX NY hNX hNY (j+1)%N
    (@coordinate_basis R (j+1)%N) (@coordinate_basisP R (j+1)%N) beta).
- exact: (@norm_finite_linear_bounded R Y X NY NX hNY hNX j.+1
    (@coordinate_basis R j.+1) (@coordinate_basisP R j.+1) gamma).
- exact: hLeft.
- exact: hRight.
- move=> v; rewrite hG (subspace_chart_plane hChart).
  have hCoordinate : beta v ord0=(@euclidean_last_block_map R j 1%N (a v)) ord0.
    rewrite /beta hom_compE.
    exact: (eq_trans (esym (@gauss_green_first_block_coordinate R j (S (a v))))
      (congr1 (fun z : R_n R 1%N=>z ord0) (@euclidean_cartesian_swap_first R j 1%N (a v)))).
  rewrite hCoordinate; split.
  + by move=> ->; rewrite ffunE.
  + move=> hZero; apply/ffunP=> i; by rewrite (ord1 i) hZero ffunE.
Qed.
