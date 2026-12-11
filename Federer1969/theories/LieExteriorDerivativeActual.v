(** Federer (1969), 4.1.34, p. 394: use the
    actual exterior derivative of the original class-one
    form from 4.1.6, p. 352. The definitions
    abbreviate the existing opaque graph and extension;
    they expose no new choice witness.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness AlternatingForms
  CurrentCoefficientNorms NormDifferentialUP NormClassOneUP NormRegularity
  ExteriorDifferentialSealed ExteriorDerivativeUP ExteriorDerivativeSealed
  PartialFunctionUP PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LieExteriorDerivativeActual.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o p).
Local Notation NY:=(@current_form_comass R h2 n p).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n p).
Variable U:set X.
Variable psi:X->Y.
Local Notation dPsi:=(@ExteriorDerivative.value R X R^o NX hNX p NY hNY U psi).

(** Source for [lie_exterior_derivative]: the original
    d psi in Federer 4.1.34, p. 394. The
    total representative is used only where the previous
    exact partial exterior derivative is defined. *)
Definition lie_exterior_derivative:X->A_m X R^o p.+1:=
  @PartialFunctionExtension.value X (A_m X R^o p.+1) dPsi 0.

(** Source for [lie_exterior_derivative_from_differential]:
    every actual first differential gives the same original
    d psi value, by 4.1.6, p. 352, used
    in the formula of 4.1.34, p. 394. *)
Lemma lie_exterior_derivative_from_differential x (L:Hom X Y):
  has_norm_differential NX NY U psi x L->
  lie_exterior_derivative x=@ExteriorDifferential.value R h2 n R^o p L.
Proof.
move=>hL;apply:(@PartialFunctionExtension.laws X (A_m X R^o p.+1) dPsi 0 x _).
apply:(@ExteriorDerivative.laws R X R^o NX hNX p NY hNY U psi x _).2.
exists L;split;first exact:hL.
exact:ExteriorDifferential.laws.
Qed.

(** Source for [lie_exterior_derivative_actual]: class-one
    psi has the actual original exterior derivative at
    every x in U, Federer 4.1.34, p. 394. *)
Theorem lie_exterior_derivative_actual:
  norm_class hNX hNY U psi 1%N->forall x,U x->
    has_exterior_derivative NX NY U psi x (lie_exterior_derivative x).
Proof.
move=>hPsi x hx.
have [D hD]:=(@norm_class_firstP R X Y NX NY hNX hNY U psi).1 hPsi.
have hL:=norm_class_one_differential hD hx.
rewrite (lie_exterior_derivative_from_differential hL).
exists (D x);split;first exact:hL.
exact:ExteriorDifferential.laws.
Qed.

(** Source for [lie_exterior_derivative_class_one_domain]:
    the partial d psi is defined on exactly U for
    the original class-one input, including empty U,
    Federer 4.1.34, p. 394. *)
Theorem lie_exterior_derivative_class_one_domain:
  norm_class hNX hNY U psi 1%N->partial_function_domain dPsi=U.
Proof.
move=>hPsi;apply/seteqP;split.
- move=>x [b hb].
  have [L [hL _]]:=(@ExteriorDerivative.laws R X R^o NX hNX p NY hNY U psi x b).1 hb.
  exact:(@norm_domain_interior_member R X NX hNX U x (norm_differential_interior hL)).
- move=>x hx;exists (lie_exterior_derivative x).
  apply:(@ExteriorDerivative.laws R X R^o NX hNX p NY hNY U psi x _).2.
  exact: (@lie_exterior_derivative_actual hPsi x hx).
Qed.
End LieExteriorDerivativeActual.
