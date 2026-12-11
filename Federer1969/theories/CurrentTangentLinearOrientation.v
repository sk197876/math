(** Federer (1969), 4.3.17(1), p. 457. The simple unit
    orientation of an injective chart differential is its
    top exterior image divided by the original Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanStiefelInnerSplitting EuclideanLinearJacobian EuclideanLinearMaps
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorOperatorEstimate ExteriorNorm TopExteriorNorm SimpleElementary
  SimpleProducts AssociatedSubspace ModuleQuotient FrameImageSpan
  ExteriorMapNormContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLinearOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation EN i := (@exterior_norm R h2 (X i)
  (@euclidean_inner_product R i) (@euclidean_inner_productP R i) m).
Variable D : Hom (X m) (X n).
Hypothesis hD : injective D.
Local Notation J := (@euclidean_linear_jacobian R m n m D).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation w := (exterior_power_map (hom_as_linear D) m top).

(** Source for [current_tangent_linear_jacobian_norm]:
    The norm of the transformed top vector is the linear Jacobian of the
    plane model in 4.3.17(1), p. 457. *)
Lemma current_tangent_linear_jacobian_norm : EN n w = J.
Proof.
have e : h2 = euclidean_two_nonzero R := Prop_irrelevance _ _.
rewrite e.
rewrite /euclidean_linear_jacobian.
symmetry.
apply: top_exterior_operator_unit_value.
exact: (@orthonormal_product_unit_norm R (euclidean_two_nonzero R) (X m)
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) m
  (@coordinate_basis R m) (@euclidean_coordinate_orthonormal_family R m)).
Qed.

(** Source for [current_tangent_linear_orienting_vector]:
    The closed plane associated with the normalized linear chart vector is
    the actual range of D, with unit length. This supports Federer
    4.3.17(1), pp. 457–458. *)
Theorem current_tangent_linear_orienting_vector (hm : (0 < m)%N) :
  simple (J^-1 *: w) /\ EN n (J^-1 *: w) = 1 /\
  (forall v, FedererSimple.T (J^-1 *: w) v <-> exists x, D x = v).
Proof.
have hJ := (@euclidean_linear_jacobian_top_positive R m n D).2 hD.
have hJ0 := lt0r_neq0 hJ.
have hW : w != 0.
  rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R n))
    current_tangent_linear_jacobian_norm; exact hJ0.
split.
- apply: (@simple_scale R (X n) m w J^-1 hm).
  rewrite exterior_power_map_e_lambda.
  exact: product_simple.
split.
- have hInv : 0 <= J^-1 by rewrite invr_ge0; exact: ltW hJ.
  by rewrite exterior_norm_scale current_tangent_linear_jacobian_norm
    (ger0_norm hInv) mulVf.
move=> v.
have hInv : J^-1 != 0 by rewrite invr_eq0.
rewrite (@associated_scale_nonzero R (X n) m w J^-1 hInv v).
rewrite exterior_map_indexed_product in hW *.
rewrite (@product_associated_space R h2 (X n) m
  (fun i => hom_as_linear D (@coordinate_basis R m i)) hW v).
symmetry.
exact: (@basis_image_finite_span R (X m) (X n) m
  (@coordinate_basis R m) (@coordinate_basisP R m)
  (fun i => D (@coordinate_basis R m i)) (hom_as_linear D)
  (fun _ => erefl _) v).
Qed.
End CurrentTangentLinearOrientation.
