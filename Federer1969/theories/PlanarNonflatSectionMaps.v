(** Federer (1969), 4.1.31, p.390:
    the original horizontal inclusion and
    first-coordinate projection are smooth and
    locally Lipschitz on the whole spaces.
    Use the preceding finite-dimensional affine law. *)
From mathcomp Require Import all_boot all_order all_algebra reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations NormClassOneUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps EuclideanAffineSmooth NormLocalLipschitzScalarProduct
  LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [planar_nonflat_inclusion_smooth]: the
    actual first-block inclusion is smooth.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_inclusion_smooth (R : realType) :
  norm_class_all_orders
    (inner_norm_real_norm (@euclidean_inner_productP R 1%N))
    (inner_norm_real_norm (@euclidean_inner_productP R 2%N))
    (fun _=>True) (@euclidean_first_injection_map R 1%N 1%N).
Proof.
exact: (@euclidean_affine_map_smooth R 1%N 2%N (fun _=>True)
  (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R 1%N)) x)
  (@euclidean_first_injection_map R 1%N 1%N)
  (linear_affine_map (hom_as_linear (@euclidean_first_injection_map R 1%N 1%N)))).
Qed.

(** Source for [planar_nonflat_projection_smooth]: the
    actual first-block projection is smooth.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_projection_smooth (R : realType) :
  norm_class_all_orders
    (inner_norm_real_norm (@euclidean_inner_productP R 2%N))
    (inner_norm_real_norm (@euclidean_inner_productP R 1%N))
    (fun _=>True) (@euclidean_first_block_map R 1%N 1%N).
Proof.
exact: (@euclidean_affine_map_smooth R 2%N 1%N (fun _=>True)
  (fun x _=>norm_full_domain_interior (inner_norm (@euclidean_inner_productP R 2%N)) x)
  (@euclidean_first_block_map R 1%N 1%N)
  (linear_affine_map (hom_as_linear (@euclidean_first_block_map R 1%N 1%N)))).
Qed.

(** Source for [planar_nonflat_inclusion_locally_lipschitz]:
    the earlier class-one local bound applies
    to the original inclusion, without a
    caller-supplied Lipschitz constant.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_inclusion_locally_lipschitz (R : realType) :
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 2%N)))
    (fun _=>True) (@euclidean_first_injection_map R 1%N 1%N).
Proof.
apply: norm_class_one_locally_metric_lipschitz.
apply: ((@norm_class_firstP R (R_n R 1%N) (R_n R 2%N)
  (inner_norm (@euclidean_inner_productP R 1%N))
  (inner_norm (@euclidean_inner_productP R 2%N))
  (inner_norm_real_norm (@euclidean_inner_productP R 1%N))
  (inner_norm_real_norm (@euclidean_inner_productP R 2%N))
  (fun _=>True) (@euclidean_first_injection_map R 1%N 1%N)).1).
exact: (@planar_nonflat_inclusion_smooth R 1%N).
Qed.

(** Source for [planar_nonflat_projection_locally_lipschitz]:
    the same original local bound applies
    to the first-coordinate projection.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_projection_locally_lipschitz (R : realType) :
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 2%N)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
    (fun _=>True) (@euclidean_first_block_map R 1%N 1%N).
Proof.
apply: norm_class_one_locally_metric_lipschitz.
apply: ((@norm_class_firstP R (R_n R 2%N) (R_n R 1%N)
  (inner_norm (@euclidean_inner_productP R 2%N))
  (inner_norm (@euclidean_inner_productP R 1%N))
  (inner_norm_real_norm (@euclidean_inner_productP R 2%N))
  (inner_norm_real_norm (@euclidean_inner_productP R 1%N))
  (fun _=>True) (@euclidean_first_block_map R 1%N 1%N)).1).
exact: (@planar_nonflat_projection_smooth R 1%N).
Qed.
