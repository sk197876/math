(** Federer (1969), 4.1.31, p. 391:
    existence of the original Gauss–Green
    boundary orientation. The printed bounded
    nonempty open set and connected
    class-one boundary are the only
    geometric hypotheses. Ambient dimension one
    is the preceding impossible topological endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms EuclideanSubmanifoldUP CoveringFamilyUP
  GaussGreenOrientationUP GaussGreenBoundaryCurrentPreparation
  GaussGreenGlobalCoefficient GaussGreenDimensionOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_boundary_orientation_exists]:
    the original complete Gauss–Green
    assertion in 4.1.31, p. 391.
    No boundary representation, normality,
    finite perimeter, connectedness of A
    or orientation-preserving chart is added.
    The actual scalar coefficient is
    proved equal to one. *)
Theorem gauss_green_boundary_orientation_exists
    (R : realType) (h2 : (1 + 1 : R) != 0) (j : nat)
    (A : set (R_n R j.+1))
    (hOpen : @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (hBound : @metric_set_bounded R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (hNonempty : exists x, A x)
    (hConnected : @connected (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1)))
      (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A))
    (hBoundary : @is_euclidean_submanifold R j.+1 j 1
      (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A)) :
  exists zeta, @is_gauss_green_boundary_orientation R h2 j A hOpen zeta.
Proof.
case: j A hOpen hBound hNonempty hConnected hBoundary => [|k]
    A hOpen hBound hNonempty hConnected hBoundary.
- have hInterior : @interior (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R 1))) A = A.
    exact: (interior_id _).1 hOpen.
  have hConnectedInterior : @connected (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R 1)))
      (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R 1))) A `\`
       @interior (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R 1))) A).
    by rewrite hInterior.
  have hEmpty := @bounded_open_one_connected_boundary_empty R A
    hOpen hBound hConnectedInterior.
  have [a ha] := hNonempty.
  exfalso; by move: ha; rewrite hEmpty.
- have [r [zeta [P [hR [hZeta [hP hEquality]]]]]] :=
    @gauss_green_boundary_current_preparation R h2 k A
      hOpen hBound hNonempty hConnected hBoundary.
  have hOne := @gauss_green_global_orientation_coefficient_one R h2 k A
    hOpen hBound hNonempty hConnected hBoundary r hR zeta hZeta P hP hEquality.
  exists zeta; split; first exact hZeta.
  rewrite hOne scale1r in hEquality.
  by rewrite hEquality.
Qed.
