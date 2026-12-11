(** Federer (1969), 3.1.22, p.236,
    used in 4.1.31, pp.389–390:
    the actual inverse coordinate differential
    is injective and has the original
    manifold tangent cone as its range.
    No orienting field is an input. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormCoordinateSystemUP NormCoordinateTangent
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  TangentConeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_coordinate_inverse_differential]:
    choose an actual class-one differential
    field from the original coordinate law;
    its rank and range follow pointwise
    from the preceding inverse-coordinate theorem.
    See Federer 3.1.22, p. 236. *)
Theorem submanifold_coordinate_inverse_differential (R : realType) n m
    (B T0 : set (R_n R n)) (V0 : set (R_n R m))
    (phi : R_n R n->R_n R m) (psi : R_n R m->R_n R n)
    (hCoordinate : is_norm_coordinate_system
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R m))
      B T0 V0 phi psi 1%N) :
  exists D : R_n R m->Hom (R_n R m) (R_n R n),
    is_norm_class_one_field (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R n)) V0 psi D /\
    (forall u,V0 u->injective (D u)) /\
    forall u,V0 u->norm_tangent_cone (inner_norm (@euclidean_inner_productP R n))
      B (psi u)=range (D u).
Proof.
pose X := R_n R n; pose S := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose NS := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNS := inner_norm_real_norm (@euclidean_inner_productP R m).
have [D hD] := (@norm_class_firstP R S X NS NX hNS hNX V0 psi).1
  (norm_coordinate_class_backward hCoordinate).
have [E hE] := (@norm_class_firstP R X S NX NS hNX hNS T0 phi).1
  (norm_coordinate_class_forward hCoordinate).
have hInverse u (hu : V0 u) :
    cancel (D u) (E (psi u)) /\
    (forall v,norm_tangent_cone NX B (psi u) v->D u (E (psi u) v)=v) /\
    norm_tangent_cone NX B (psi u)=range (D u).
  have hMember := norm_coordinate_backward_membership hCoordinate hu.
  have hBack : has_norm_differential NS NX V0 psi (phi (psi u)) (D u).
    rewrite (norm_coordinate_cancel hCoordinate hu).
    exact: (@norm_class_one_differential R S X NS NX V0 psi D hD u hu).
  exact: (@norm_coordinate_tangent_inverse R X S NX NS hNX hNS B T0 V0 phi psi
    1%N (psi u) (E (psi u)) (D u) hCoordinate hMember.1 hMember.2
    (norm_class_one_differential hE hMember.2) hBack).
exists D; split; first exact: hD.
split.
- move=> u hu; exact: can_inj (@hInverse u hu).1.
- move=> u hu; exact: (@hInverse u hu).2.2.
Qed.
