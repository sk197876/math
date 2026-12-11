(** Federer (1969), 4.2.26, pp. 424 and 431. Two common
    compact neighbourhoods contain the points of the
    finite cuts and all their images at unit scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentCompactTubeIndex EuclideanClosedSupportTube
  CompactLipschitzRetractEnlargement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_unit_compact_indices]: take
    the compact neighbourhoods as in Federer 4.1.14, p. 370,
    with the 2n displacement in 4.2.9(4), p. 406, for the
    flat limits in the deformation on p. 431. *)
Lemma nu_deformation_unit_compact_indices (R : realType) n
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP
  R n))
      (fun _ : R_n R n => True)) :
  exists L M : smooth_compact_set (inner_norm_real_norm
  (@euclidean_inner_productP R n))
      (fun _ : R_n R n => True),
    (forall x, smooth_compact_carrier K x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) (smooth_compact_carrier L)
  x) /\
    (forall x, @euclidean_closed_support_tube R n
      (smooth_compact_carrier L) (2 * n%:R) x ->
      norm_domain_interior (inner_norm (@euclidean_inner_productP R n))
        (smooth_compact_carrier M) x).
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose U := fun _ : X => True.
pose hU := fun (x : X) (_ : U x) => @norm_full_domain_interior R X NX x.
have [L [hKL _]] := @compact_lipschitz_retract_enlargement R n U hU K.
pose H := @current_compact_closed_tube_index R n U L (2*n%:R) (fun _ _ => I).
have [M [hHM _]] := @compact_lipschitz_retract_enlargement R n U hU H.
by exists L, M.
Qed.
