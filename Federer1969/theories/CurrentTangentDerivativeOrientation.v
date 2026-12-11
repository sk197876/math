(** Federer (1969), 4.3.17(1), p. 457. The orientation of the
    transformed affine plane is precisely the normalized
    differential model, by the orientation transport in 4.1.31. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorMapScaling ExteriorNorm EuclideanLinearJacobian
  CurrentTangentLinearOrientation
  TensorUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDerivativeOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation EN := (@exterior_norm R h2 (X n)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Variable i : Hom (X m) (X n).
Variable L : Hom (X n) (X n).
Local Notation D := (hom_comp L i).
Hypothesis hi : injective i.
Local Notation J F := (@euclidean_linear_jacobian R m n m F).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation w F := (exterior_power_map (hom_as_linear F) m top).
Local Notation v := (exterior_power_map (hom_as_linear L) m ((J i)^-1 *: w i)).

(** Source for [current_tangent_derivative_orientation]:
    The two Jacobian normalizations yield the same unit vector as
    normalizing the image of the composite chart derivative. This supports
    Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_derivative_orientation : (EN v)^-1 *: v =
  (J D)^-1 *: w D.
Proof.
have hiJ := (@euclidean_linear_jacobian_top_positive R m n i).2 hi.
have hiJ0 := lt0r_neq0 hiJ.
have hInv : 0 <= (J i)^-1 by rewrite invr_ge0; exact: ltW hiJ.
have e : hom_as_linear D =1 linear_comp (hom_as_linear L) (hom_as_linear i).
  by move=> x; rewrite hom_as_linearE hom_compE.
have hW : exterior_power_map (hom_as_linear L) m (w i) = w D.
  rewrite (exterior_power_map_ext e).
  exact: (@exterior_power_map_composition R (X m) (X n) (X n)
    (hom_as_linear i) (hom_as_linear L) m top).
have hV : v = (J i)^-1 *: w D by rewrite linearZ hW.
rewrite hV exterior_norm_scale (ger0_norm hInv)
  (@current_tangent_linear_jacobian_norm R h2 n m D).
by rewrite invfM invrK scalerA mulrAC mulfV ?mul1r ?mulr1.
Qed.
End CurrentTangentDerivativeOrientation.
