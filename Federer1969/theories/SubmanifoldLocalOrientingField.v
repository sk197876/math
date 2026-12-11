(** Federer (1969), 4.2.29, p. 434. The local orienting
    fields of 4.1.31 are available on every differentiable
    coordinate patch before the positive sign is selected. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormRegularity NormClassOneUP NormBoundedLinearTopology
  NormCoordinateSystemUP NormCoordinateTangent
  SubmanifoldCoordinateSystems SubmanifoldCoordinateOrientation
  EuclideanSubmanifoldUP TangentConeUP
  CurrentCoefficientNorms SubmanifoldOrientationUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [submanifold_local_orienting_field]:
    the normalized differential fields in Federer 4.1.31,
    p. 389, on the coordinate patches used to orient the
    regular locus in 4.2.29, p. 434. *)
Theorem submanifold_local_orienting_field (R : realType)
    (h2 : (1+1:R) != 0) n m (B : set (R_n R n)) a :
  @is_euclidean_submanifold R n m 1%N B -> B a ->
  let XT := real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n)) in
  let VT := real_norm_metric_space (@current_vector_mass_real_norm R h2 n m) in
  exists O : set (R_n R n), @open XT O /\ O a /\
  exists eta : set_type ((B `&` O) : set XT) -> VT,
    @is_submanifold_orienting_field R h2 n m (B `&` O) eta.
Proof.
move=> hB ha XT VT.
pose X := R_n R n.
pose Z := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose NZ := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNZ := inner_norm_real_norm (@euclidean_inner_productP R m).
have [T [V [phi [psi [haT hCoord]]]]] :=
  @submanifold_coordinate_system_exists R n m 1%N B hB a ha.
have hPhi := norm_coordinate_class_forward hCoord.
have hPsi := norm_coordinate_class_backward hCoord.
have [E hE] := (@norm_class_firstP R X Z NX NZ hNX hNZ T phi).1 hPhi.
have [D hD] := (@norm_class_firstP R Z X NZ NX hNZ hNX V psi).1 hPsi.
have hOpen : @open XT T.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX T x).1
    ((norm_class_continuous hPhi hx).1).
have hDR u (hu : V u) :
    injective (D u) /\ norm_tangent_cone NX B (psi u) = range (D u).
  have [hInB hInT] := norm_coordinate_backward_membership hCoord hu.
  have hD' : has_norm_differential NZ NX V psi (phi (psi u)) (D u).
    rewrite (norm_coordinate_cancel hCoord hu).
    exact: (norm_class_one_differential hD hu).
  have [hL [_ hR]] := @norm_coordinate_tangent_inverse R X Z NX NZ hNX hNZ
    B T V phi psi 1%N (psi u) (E (psi u)) (D u) hCoord hInB hInT
    (norm_class_one_differential hE hInT) hD'.
  exact: conj (can_inj hL) hR.
exists T; split=> //; split=> //.
exists (@submanifold_coordinate_orientation R h2 n m (B `&` T) phi D).
exact: (@submanifold_coordinate_orientation_laws R h2 n m B T V phi psi
  hCoord D hD (fun u hu => (@hDR u hu).1) (fun u hu => (@hDR u hu).2)
  T hOpen (@subset_refl X T)).
Qed.
