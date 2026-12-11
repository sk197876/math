(** Federer (1969), 4.2.29, p. 435. The locally flat boundary
    of the regular-locus current vanishes in U because its
    support there is a subset of the Hausdorff-null singular set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP HermitianRealImaginary StandardHermitian
  HolomorphicCoordinateNorm ComplexNormUP ComplexEuclideanCoordinates
  HolomorphicVarietyGermUP HolomorphicSetDimension HolomorphicSetLocalDepth
  BoundedNaturalSupremumUP HolomorphicRegularLocusSealed
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentBoundary CurrentBoundarySupport
  CurrentLocallyFlatBoundary IntegralCurrentClassesUP
  IntegralCurrentLocalClasses
  HausdorffMeasure SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationBoundary AnalyticChainLocalSupportNull
  HolomorphicChainUP HolomorphicVarietyCurrentMeasure
  HolomorphicVarietyCurrentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicVarietyCurrentBoundary.
Variable R : realType.
Variables n j : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation cb := (hermitian_real_inner_product
  (@standard_hermitian_productP R n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Variables W U A S : set CX.
Hypothesis hA : @open CT A.
Hypothesis hU : @open CT U.
Hypothesis hSA : S `<=` A.
Hypothesis hAW : A `<=` W.
Hypothesis hUA : U `<=` A.
Hypothesis hS : @is_holomorphic_set_in R CX (inner_norm cb) hNC A S.
Hypothesis hDim : @holomorphic_set_dimension R n S = j.+1.
Hypothesis hClU : W `&` @closure CT U `<=` A.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation L := (@HolomorphicRegularLocus.value R n j.+1 A S).
Local Notation LR := (unpair @^-1` L).
Local Notation M := (LR `&` UR).
Variable J : set X.
Local Notation B := (\bigcup_(a in J) @connected_component XT M a).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation q := (j+j.+1)%N.
Local Notation p := (j.+1+j.+1)%N.
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) p)).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Local Notation spt d := (@current_support R h2 (n+n) WR hW d).

(** Source for [holomorphic_variety_components_boundary]:
    the positive-dimensional example in Federer 4.2.29,
    p. 435 is boundary-free on U, by the original support
    theorem and its H^(2m-1)-null singular carrier. *)
Theorem holomorphic_variety_components_boundary (zeta : BT -> VT) (Q : C) :
  @is_submanifold_orienting_field R h2 (n+n) p B zeta ->
  @is_submanifold_orientation_current R h2 (n+n) p WR hW B zeta Q ->
  @is_locally_rectifiable_current R h2 (n+n) WR hW p Q ->
  spt p Q `<=` @closure XT B ->
  @holomorphic_chain_boundary_free R n h2 W hW U p Q.
Proof.
move=> hField hAction hRect hSup.
have [hOpen [hSub [hBM hBCl]]] := @holomorphic_regular_components_geometry
  R n j.+1 U A S hU J.
have hBW : B `<=` WR by move=> x hx;
  exact: (@hAW (unpair x) (@hUA (unpair x) (hBM x hx).2)).
have hBWR := @holomorphic_regular_components_closure R n j.+1
  W U A S hU hS hClU J.
have hFinite := @holomorphic_regular_components_locally_finite
  R n j.+1 W U A S hA hU hSA hS hDim hClU J.
pose P := @current_boundary R h2 (n+n) q WR hW Q.
have hBound := @submanifold_orientation_current_boundary_support
  R h2 (n+n) q WR hW B zeta hBW hSub hFinite hField Q hAction.
have hPQ := @current_boundary_support_subset R h2 (n+n) q WR hW Q.
have hPSing : (spt q P `&` UR) `<=` (unpair @^-1` (S `\` L)).
  move=> x [hxP hxU].
  have hxBQ := hSup x (hPQ x hxP).
  have [hxW hxNotB] := @hBound x hxP.
  split; first exact: hBWR x (conj hxW hxBQ).
  move=> hxL; apply: hxNotB.
  exact: hBCl x (conj (conj hxL hxU) hxBQ).
have hStrict : (j+j < q)%N by rewrite addnS.
have hNull := @holomorphic_variety_paired_singular_null R n A S hA hSA hS
  j q hDim hStrict.
have hMn : (j.+1 <= n)%N.
  case: (pselect (S = set0))=> hEmpty.
  - have hZ := bounded_natural_supremum_empty
      (@holomorphic_set_dimension_laws R n S) hEmpty.
    by rewrite hDim in hZ.
  have [a [ha hEq]] := bounded_natural_supremum_attained
    (@holomorphic_set_dimension_laws R n S) hEmpty.
  by rewrite -hDim -hEq; exact: holomorphic_set_local_depth_bound.
have hQn : (p <= n+n)%N := leq_add hMn hMn.
have hqn : (0 < q <= n+n)%N.
  apply/andP; split.
  - by rewrite addnS.
  exact: leq_trans (leqnSn q) hQn.
have hPFlat := @locally_flat_current_boundary R h2 (n+n) q WR hW Q
  (locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat hRect)).
have hURO := @holomorphic_chain_real_domain_open R n U hU.
have hURW : UR `<=` WR by move=> x hx; exact: (@hAW (unpair x) (@hUA (unpair
  x) hx)).
have hOutside := @analytic_chain_local_support_hausdorff_null R h2 (n+n) q
  WR hW P UR _ hqn hPFlat hURO hURW hPSing hNull.
by move=> x hx hSpt; exact: (hOutside x hSpt).2 hx.
Qed.
End HolomorphicVarietyCurrentBoundary.
